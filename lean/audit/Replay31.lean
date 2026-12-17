import Lean.Elab.Command

/-!
# Compatibility entry point for Theorem 3.1

The original command `lake env lean audit/Replay31.lean` now delegates
the entire replay to the stock checker. This file neither imports the
target nor recompiles helpers. Run the checker directly for the same test.
-/
run_cmd do
  let result ← IO.Process.output {
    cmd := "leanchecker"
    args := #["--fresh", "-v", "Cue.Theorem31"] }
  if result.exitCode != 0 then
    throwError "leanchecker exited with {result.exitCode}\n{result.stdout}\n{result.stderr}"
  Lean.logInfo m!"{result.stdout.trimAscii.toString}\nPASS: leanchecker exited with status 0."
