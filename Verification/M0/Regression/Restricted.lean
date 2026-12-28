import Verification.M0.Regression.RestrictedSource
import Verification.M0.Output

/-! Reuse the source profile with fewer active CPUs and new hardware
parameters. A disabled slot cannot be reactivated by a compatible edit. -/
namespace M0.RestrictedChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def reduced (dt : File) : Option File := do
  let a ← withStatus dt 2 false
  let b ← withId a 3 13
  let c ← withTimebase b 12000000
  return withBank c ⟨0x80000000,2^33⟩

elab "reduced_cpus%" : term => do
  let some f := reduced source | throwError "bad DTB fixture"
  return M0.Regression.fileExpr f

def target : File := reduced_cpus%
example : reduced source = some target := by kernel_rfl
def unsupported := (withStatus target 1 true).get (by decide +kernel)

verify_input target using_restricted source, sourceProfile as selected

example : Runtime.discover target = some ⟨⟨0x80000000,2^33⟩,[0,13]⟩ := by kernel_rfl
example : selectedPlan.map (fun p => (p.supervisor.isSome,p.reset.isSome)) = some (true,true) := by
  kernel_rfl
example : Raw.compatible source unsupported = true := by kernel_rfl
example : Restricted.accepts source unsupported = false := by kernel_rfl
example : Restricted.accepts source (Edit.put target 1252 97) = false := by kernel_rfl

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
  [MachGS hlc GF] [CurCtx]

theorem log : LogSafety (GF := GF) target := selectedFile.log

theorem reuse {dt : File} (ok : Restricted.accepts source dt = true) :
    LogSafety (GF := GF) dt :=
  (BootFile.of_restricted sourceProfile ok).log

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``sourceProfile, ``selectedFile, ``selected, ``log, ``reuse] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.RestrictedChecks
