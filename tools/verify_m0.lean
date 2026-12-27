import Verification.M0

/-! Run `lake lean tools/verify_m0.lean` from the repository root.
Lake builds the imported proofs. Check the files again here so that a
direct Lean invocation cannot silently report an old artifact. -/
open Lean M0

private def checkInput (path : System.FilePath) (embedded : M0.File) : Elab.Command.CommandElabM Unit := do
  let actual := M0.File.pack (← IO.FS.readBinFile path)
  unless actual.size == embedded.size && actual.chunks == embedded.chunks do
    throwError "Stale verification input {path}. Run lake lean tools/verify_m0.lean"

run_cmd do
  let path ← Inputs.treePath
  checkInput ".lake/m0/m0.elf" Artifact.elf
  checkInput path FileChecks.dt
  let slots := FileChecks.choices.layout.isa.plan.rounds.length
  logInfo m!"M0 checked against {path} (CPU slots = {slots}). Reset and supervisor proofs reach fmt::write for all valid selections."
