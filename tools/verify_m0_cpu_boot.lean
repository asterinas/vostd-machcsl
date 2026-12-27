import verify_m0_args
import verify_m0_cpus
import M0.Runtime.Reloc.Family.Settings

/-! Apply the two-slot ELF certificate to all nonempty enabled subsets.
Build both imports as described in docs/m0.md before running this file. -/

namespace M0.CpuChecks
open MachCSL
attribute [local instance] cpuBoard cpuWindow

open Runtime.Reloc.Family

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

private def left := (Slot.find src 0).get (by decide +kernel)
private def right := (Slot.find src 1).get (by decide +kernel)
private def clock := (timebaseField src).get (by decide +kernel)
private def fields : List (Setting src) :=
  [(left.regField,3),(right.regField,13),(clock,12000000)]

example : Setting.Disjoint fields := by decide +kernel
example : Setting.applyAll board.ram fields = both := by kernel_rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem movedBoot : Reached (GF := GF) both 13 :=
  sparseBoot ArgumentChecks.family rfl ArgumentChecks.code.onBoard

theorem live13 : Reached (GF := GF) only13 13 :=
  Runtime.fromCpuDevice (target := 1) ArgumentChecks.family variants
    (firstFailed ArgumentChecks.family rfl) ArgumentChecks.code.onBoard (by kernel_rfl)

theorem live3 : Reached (GF := GF) only3 3 :=
  secondFailedBoot ArgumentChecks.family rfl ArgumentChecks.code.onBoard

run_cmd do
  let old ← Lean.collectAxioms ``M0.Runtime.fromCertifiedDevice
  for proof in [``movedBoot,``live13,``live3] do
    let deps ← Lean.collectAxioms proof
    let new := deps.filter fun ax => !old.contains ax
    Lean.logInfo m!"{proof} additional dependencies {new}"
    unless new.isEmpty do throwError "unexpected dependencies"

end M0.CpuChecks
