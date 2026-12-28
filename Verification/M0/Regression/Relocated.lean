import Verification.M0.Regression.Shifted
import Verification.M0.Rebuild

/-! Reuse a traversal whose search lengths differ from the shared
patterns. No query or instruction trace appears in the hardware theorem. -/
namespace M0.Shifted
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

theorem profile : Uniform image target :=
  .loop (c := evidence) (p := ⟨evidenceISA,evidenceISA_valid⟩)
    ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel⟩ (by kernel_rfl)

def table : CpuTable target := (CpuTable.read target).get (by kernel_rfl)
theorem valid : table.Valid := by decide +kernel

theorem exactly (other : File) :
    Raw.compatible target other = true ↔
      ∃ hw : Hardware, hw.encodable ∧
        ∃ xs : List (Payloads.Update target), SameBytes (table.patched hw xs) other :=
  table.compatible_iff_generated profile valid (by decide +kernel)

theorem reconfigured [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (hw : Hardware) (fits : hw.encodable) (xs : List (Payloads.Update target))
    (wanted reserve : Option Nat) :
    Result (GF := GF) (table.patched hw xs) wanted reserve
      (some (planFor target (hw.resources table.rows.length) wanted reserve)) :=
  hardware_result table profile valid (by kernel_rfl) hw fits xs

run_cmd do
  for name in [``exactly,``reconfigured] do
    let deps ← Lean.collectAxioms name
    let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.Shifted
