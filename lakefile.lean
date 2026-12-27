import Lake

open System Lake DSL

package «vostd-machcsl» where testDriver := "Tests"

require iris from git "https://github.com/leanprover-community/iris-lean"@"v4.37.1"/"Iris"

require «lean-sail» from git "https://github.com/rems-project/lean-sail"@"v10"

@[default_target] lean_lib M0

lean_lib Tests where roots :=
  #[`Tests.Smoke, `Tests.ArchSem, `Tests.LRSC, `Tests.M0, `Tests.SharedPages, `Tests.UserPages]

-- Keep the elaboration behaviour assumed by the imported Iris proofs.
@[default_target] lean_lib MachCSL where leanOptions :=
  #[⟨`backward.isDefEq.respectTransparency, false⟩, ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`linter.unusedVariables, false⟩, ⟨`linter.unusedSectionVars, false⟩]

@[default_target] lean_lib LeanRV64D where
  srcDir := "model/Lean_RV64D"
  globs := #[`LeanRV64D.*]
  leanOptions := #[⟨`weak.linter.style.nameCheck, false⟩]
  moreLeanArgs := #["--tstack=400000"]
  moreLeancArgs := #["-fbracket-depth=500"]

-- External files read by term elaborators are invisible to Lean imports.
-- Track binary content and the input selection only for the optional proofs.
target m0Inputs pkg : Unit := do
  let dir := pkg.dir / ".lake" / "m0"
  let selected ← IO.getEnv "M0_ARGS_DTB"
  let strict ← IO.getEnv "M0_REQUIRE_SHARED"
  let replay ← IO.getEnv "M0_REPLAY_SHARED"
  let flags ← Job.async do
    addTrace (.ofHash (Hash.ofHashable (selected, strict, replay)) "M0 verification options")
  let mut inputs := flags.mix (← inputBinFile (dir / "m0.elf"))
  for file in ["virt.dtb", "virt-2-64.dtb", "virt-4-128.dtb", "virt-8-256.dtb"] do
    let path := dir / file
    if ← path.pathExists then
      inputs := inputs.mix (← inputBinFile path)
  if let some file := selected then
    inputs := inputs.mix (← inputBinFile (pkg.dir / file))
  return inputs

lean_lib Verification where
  roots := #[`Verification.M0]
  needs := #[m0Inputs]
  moreLeanArgs := #["-j2", "-M", "8000"]
