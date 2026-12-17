import LeanChecker.Replay

/-! Replay whole modules in dependency order with Lean's standard checker.

For each level, import the external libraries and lower levels plus any computational
modules of this level. Replay every other project module of that level using the kernel.
Levels count the largest number of modules with native Boolean checks
on an import path. No target module may already occur in its base.
Recheck.lean separately checks theorem bodies including native checks. -/
open Lean

namespace CueAudit

structure Item where
  name : Name
  data : ModuleData
  level : Nat
  nativeCount : Nat

def collect (e : Environment) : IO (Array Item × Array Import) := do
  let mut items := #[]
  let mut deps : Array Import := #[]
  let mut seen : NameSet := {}
  let mut levels : NameMap Nat := {}
  for name in e.header.moduleNames, data in e.header.moduleData do
    unless (`Cue).isPrefixOf name do continue
    let mut level := 0
    for i in data.imports do
      if (`Cue).isPrefixOf i.module then
        let some d := levels.find? i.module
          | throw <| IO.userError s!"missing earlier import {i.module}"
        level := max level d
      else if !seen.contains i.module then
        seen := seen.insert i.module
        deps := deps.push { module := i.module }
    let mut nativeCount := 0
    for ci in data.constants do
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"unexpected assumption {ci.name}"
      if ci matches .thmInfo _ then
        if ci.getUsedConstantsAsSet.contains ``Lean.ofReduceBool then
          nativeCount := nativeCount + 1
    if nativeCount > 0 then level := level + 1
    levels := levels.insert name level
    items := items.push {name, data, level, nativeCount}
  return (items, deps)

def checkLevel (items : Array Item) (deps : Array Import) (level : Nat) : IO Nat := do
  let targets := items.filter fun m => m.nativeCount == 0 && m.level == level
  if targets.isEmpty then return 0
  let sources := items.filter fun m =>
    m.level < level || (m.nativeCount > 0 && m.level == level)
  let imports := deps ++ sources.map fun m => { module := m.name }
  let base ← importModules imports {}
  let mut entries : Std.HashMap Name ConstantInfo := {}
  let mut statements := 0
  for m in targets do
    if base.header.moduleNames.contains m.name then
      throw <| IO.userError s!"target already imported {m.name}"
    for ci in m.data.constants do
      if ci matches .thmInfo _ then
        if ci.isUnsafe || ci.isPartial then
          throw <| IO.userError s!"invalid theorem {ci.name}"
        statements := statements + 1
      if let some old := entries[ci.name]? then
        if old.type != ci.type || old.levelParams != ci.levelParams then
          throw <| IO.userError s!"inconsistent declarations {ci.name}"
      entries := entries.insert ci.name ci
  let checked ← base.replay' entries
  for m in targets do
    for ci in m.data.constants do
      if ci matches .thmInfo _ then
        let some (.thmInfo fresh) := checked.toKernelEnv.find? ci.name
          | throw <| IO.userError s!"missing theorem {ci.name}"
        if fresh.type != ci.type then
          throw <| IO.userError s!"wrong type for {ci.name}"
  IO.println s!"Level {level} passed. Modules {targets.size}, theorem entries {statements}."
  (← IO.getStdout).flush
  return targets.size

end CueAudit

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `Cue}] {}
  let (items, deps) ← CueAudit.collect full
  let certs := items.filter fun m => m.nativeCount > 0
  let count := certs.foldl (fun n m => n + m.nativeCount) 0
  IO.println s!"Native modules ({count} checks) {certs.map (·.name)}"
  (← IO.getStdout).flush
  let mut done := 0
  let last := items.foldl (fun a m => max a m.level) 0
  if !args.isEmpty then
    let [arg] := args | throw <| IO.userError "provide one level or no arguments"
    let some i := arg.toNat? | throw <| IO.userError "expected a level number"
    if last < i then throw <| IO.userError s!"level must be at most {last}"
    let n ← CueAudit.checkLevel items deps i
    IO.println s!"PASS: level {i}, {n} replayed modules."
    return
  for i in [:last+1] do
    done := done + (← CueAudit.checkLevel items deps i)
  unless done > 0 && done + certs.size == items.size && count == 24 do
    throw <| IO.userError "unexpected coverage or native count"
  IO.println s!"PASS: replayed {done} modules outside the {certs.size} native modules."
