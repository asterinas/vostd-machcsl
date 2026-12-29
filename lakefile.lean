import Lake

open System Lake DSL

package «vostd-machcsl» where testDriver := "Tests"

require iris from git "https://github.com/leanprover-community/iris-lean"@"v4.37.1"/"Iris"

require «lean-sail» from git "https://github.com/rems-project/lean-sail"@"v10"

@[default_target] lean_lib M0 where
  -- Compile the generators too, without importing them into the proof API.
  globs := #[.one `M0, .one `M0.Certificates.Generation.ISA]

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

-- Attach each external input only to the module that reads it. The Lean
-- import graph propagates the resulting trace to consumers of its proof.
target m0Elf pkg : Unit := do
  return (← inputBinFile (pkg.dir / ".lake" / "m0" / "m0.elf")).map fun _ => ()

private def treeInput (dir : FilePath) (name : String) (fallback : Option String := none) :
    FetchM (Job Unit) := do
  let selected ← IO.getEnv name
  let choice ← Job.async do
    addTrace (.ofHash (Hash.ofHashable selected) name)
  let some filename := selected <|> fallback | return choice
  let path := dir / filename
  -- The reference ELF checks can run without the default tree.
  if selected.isNone && !(← path.pathExists) then return choice
  return choice.mix (← inputBinFile path)

target m0Tree pkg : Unit := treeInput pkg.dir "M0_ARGS_DTB" (some ".lake/m0/virt.dtb")
target m0ObservedTree pkg : Unit := treeInput pkg.dir "M0_OBSERVED_DTB"

target m0Fixtures pkg : Unit := do
  let mut files := Job.nil "M0 configuration fixtures"
  for file in ["virt.dtb", "virt-2-64.dtb", "virt-4-128.dtb", "virt-8-256.dtb"] do
    files := files.mix (← inputBinFile (pkg.dir / ".lake" / "m0" / file))
  return files

target m0Pools pkg : Unit := do
  return (← inputBinFile (pkg.dir / ".lake" / "m0" / "virt-2-64.dtb")).map fun _ => ()

private def trackOption (name : String) : FetchM (Job Unit) := do
  let enabled := (← IO.getEnv name) == some "1"
  Job.async do addTrace (.ofHash (Hash.ofHashable enabled) name)

target m0StrictISA : Unit := trackOption "M0_REQUIRE_SHARED"
target m0Replay : Unit := trackOption "M0_REPLAY_SHARED"

private def verificationArgs := #["-j2", "-M", "8000"]

-- Lake resolves the more specific libraries below before the umbrella root.
lean_lib Verification where
  roots := #[`Verification.M0]
  moreLeanArgs := verificationArgs

lean_lib VerificationImage where
  roots := #[`Verification.M0.Image]
  needs := #[m0Elf]
  moreLeanArgs := verificationArgs

lean_lib VerificationDeviceTree where
  roots := #[`Verification.M0.DeviceTree]
  needs := #[m0Tree]
  moreLeanArgs := verificationArgs

lean_lib VerificationObservedSource where
  roots := #[`Verification.M0.ObservedSource]
  needs := #[m0ObservedTree]
  moreLeanArgs := verificationArgs

lean_lib VerificationConfigs where
  roots := #[`Verification.M0.Fixtures, `Verification.M0.Regression.Configs]
  needs := #[m0Fixtures]
  moreLeanArgs := verificationArgs

lean_lib VerificationPools where
  roots := #[`Verification.M0.Regression.Pools]
  needs := #[m0Pools]
  moreLeanArgs := verificationArgs

lean_lib VerificationISA where
  roots := #[`Verification.M0.Regression.ISA]
  needs := #[m0StrictISA]
  moreLeanArgs := verificationArgs

lean_lib VerificationSearch where
  roots := #[`Verification.M0.Regression.Search]
  needs := #[m0Replay]
  moreLeanArgs := verificationArgs
