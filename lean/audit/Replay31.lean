import Cue.Period
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Topology.Algebra.Star.Unitary
import Lean
import LeanChecker.Replay

/-!
# Replay the 175 project modules required for Theorem 3.1

Run with `lake env lean audit/Replay31.lean` after `lake build Cue.Theorem31`.

The compiler needs the executable parser and sparse arithmetic. Replay their
three source modules against external libraries first. The second pass uses
the imports above, with exactly these three project modules. Rebuild every
Boolean reduction helper from its definition, then replay all remaining
declarations. No module with a native check is imported in the checking
environment. This still trusts Lean's compiler and Boolean reduction rule.
-/
open Lean
namespace CueReplay31

abbrev Table := Std.HashMap Name ConstantInfo
def initial := #[`Cue.Sparse, `Cue.Input, `Cue.Period]

/-- Topological order of the local definitions required by a Boolean helper. -/
def visit (src : Table) : Nat → Name → StateT (NameSet × Array Name) IO Unit
  | 0, _ => throw <| IO.userError "exhausted the declaration table"
  | fuel+1, n => do
    let some ci := src[n]? | return
    if (← get).1.contains n then return
    modify fun s => (s.1.insert n, s.2)
    for dep in ci.getUsedConstantsAsSet do visit src fuel dep
    modify fun s => (s.1, s.2.push n)

/-- Use Lean's normal declaration checker and synchronous compiler. -/
def recompile (src : Table) (names : Array Name) : CoreM Unit := do
  for n in names do
    let some ci := src[n]? | throwError "Missing declaration {n}"
    if (← getEnv).contains n || ci.isUnsafe || ci.isPartial ||
        ci.getUsedConstantsAsSet.contains ``Lean.ofReduceBool then
      throwError "Unexpected dependency {n}"
    match ci with
    | .defnInfo d => addAndCompile (.defnDecl d)
    | .thmInfo t => addDecl (.thmDecl t)
    | _ => throwError "Unexpected declaration kind for {n}"
    if (← get).messages.hasErrors then throwError "Compiler error for {n}"

/-- No target proof may be present in its checking environment. -/
def replay (base : Environment) (table : Table) : IO Nat := do
  for (n, ci) in table do
    if ci matches .thmInfo _ then
      if (base.toKernelEnv.find? n).isSome || ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"unexpected theorem {n}"
  let checked ← base.replay' table
  let mut proofs := 0
  for (n, ci) in table do
    if let .thmInfo th := ci then
      let some (.thmInfo t) := checked.toKernelEnv.find? n
        | throw <| IO.userError s!"missing theorem {n}"
      unless t.type == th.type && t.levelParams == th.levelParams && t.value == th.value do
        throw <| IO.userError s!"changed theorem {n}"
      proofs := proofs + 1
  return proofs

def check (base : Environment) : IO Unit := do
  -- This environment supplies data to inspect. Neither pass uses it as its base.
  let source ← importModules #[{ module := `Cue.Theorem31 }] {}
  let modules := source.header.moduleNames.filter ((`Cue).isPrefixOf ·)
  let existing := base.header.moduleNames.filter ((`Cue).isPrefixOf ·)
  unless modules.size == 175 && existing == initial do
    throw <| IO.userError s!"unexpected module counts or imports {modules.size}, {existing}"
  let mut libs := #[]
  let mut front : Table := {}
  let mut rest : Table := {}
  let mut helpers : Array Name := #[]
  let mut repeats := 0
  for m in source.header.moduleNames, data in source.header.moduleData do
    unless (`Cue).isPrefixOf m do continue
    for i in data.imports do
      if (`Cue).isPrefixOf i.module then continue
      if !base.header.moduleNames.contains i.module then
        throw <| IO.userError s!"missing library {i.module}"
      if initial.contains m then libs := libs.push { module := i.module : Import }
    for c in data.constants do
      if c matches .axiomInfo _ then throw <| IO.userError s!"unexpected assumption {c.name}"
      if initial.contains m then
        front := front.insert c.name c
      else
        if let some old := rest[c.name]? then
          -- Two modules can request the same generated equation lemma.
          let .thmInfo t := c | throw <| IO.userError s!"duplicate declaration {c.name}"
          let .thmInfo u := old | throw <| IO.userError s!"duplicate declaration {c.name}"
          unless t.type == u.type && t.levelParams == u.levelParams && t.value == u.value do
            throw <| IO.userError s!"conflicting proofs of {c.name}"
          repeats := repeats + 1
        rest := rest.insert c.name c
      if c matches .thmInfo _ then
        let deps := c.getUsedConstantsAsSet
        if deps.contains ``Lean.ofReduceBool then
          let [h] := deps.toList.filter (·.toString.contains "_nativeDecide")
            | throw <| IO.userError s!"unrecognized native reduction in {c.name}"
          if initial.contains m || helpers.contains h || (IR.findEnvDecl base h).isSome then
            throw <| IO.userError s!"unexpected helper {h}"
          helpers := helpers.push h
  let external ← importModules libs {}
  if external.header.moduleNames.any ((`Cue).isPrefixOf ·) then
    throw <| IO.userError "project module in the initial checking environment"
  let count ← replay external front
  IO.println s!"Replayed {initial.size} arithmetic modules, {count} theorems."
  let action := helpers.forM (visit rest (rest.size + 1))
  let (_, _, names) ← action.run ({}, #[])
  let ctx : Core.Context := { fileName := "Replay31.lean", fileMap := default
                              options := Elab.async.set {} false, maxHeartbeats := 0 }
  let (_, st) ← (recompile rest names).toIO ctx { env := base }
  for h in helpers do
    unless (IR.findEnvDecl st.env h).isSome do throw <| IO.userError s!"no code for {h}"
  let mut supportProofs := 0
  for n in names do
    if let some (.thmInfo _) := rest[n]? then supportProofs := supportProofs + 1
    rest := rest.erase n
  IO.println s!"Rechecked {names.size} declarations for {helpers.size} recompiled helpers."
  let total := count + supportProofs + (← replay st.env rest)
  unless total == 2906 && repeats == 5 && helpers.size == 18 do
    throw <| IO.userError s!"unexpected coverage {total}, {repeats}, {helpers.size}"
  IO.println s!"Verified {total} distinct proof names and {repeats} identical repetitions."
  IO.println s!"PASS: {modules.size} project modules, {total+repeats} theorem entries and {helpers.size} native checks."

end CueReplay31

set_option maxHeartbeats 0 in
run_cmd do CueReplay31.check (← getEnv)
