import Cue

/-! Recheck the stored proof expressions with the kernel in the imported
environment. Native Boolean helpers and their interpreter code are available
in this environment. This supplements the source build and dependency audit. -/

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut modules := 0
  let mut nativeUses := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Cue).isPrefixOf mod do continue
    modules := modules + 1
    for info in data.constants do
      let .thmInfo th := info | continue
      match Kernel.check env {} th.value with
      | .error ex => throwError "kernel check failed for {th.name}: {ex.toMessageData {}}"
      | .ok ty =>
        match Kernel.isDefEq env {} ty th.type with
        | .ok true => pure ()
        | .ok false => throwError "type mismatch for {th.name}"
        | .error ex => throwError "type comparison failed for {th.name}: {ex.toMessageData {}}"
      if info.getUsedConstantsAsSet.contains ``Lean.ofReduceBool then
        nativeUses := nativeUses + 1
      checked := checked + 1
  unless modules > 0 && checked > 0 && nativeUses == 14 do
    throwError "missing project modules or proofs, or an unexpected number of native checks"
  logInfo m!"PASS: checked {checked} proof expressions in {modules} project modules, including {nativeUses} direct uses of Lean.ofReduceBool."
