import Verification.M0.Regression.ISAString
import Verification.M0.External
import Verification.M0.Fixtures

/-! The firmware can omit both ISA properties. This exercises the
linked diagnostic-level check and distinguishes a skipped update
from an empty set of reported extensions. -/
namespace M0.MissingIsaChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

-- Rename only the property key in the strings block. Both encodings
-- are now absent, while status, MMU, type and hart ID remain valid.
def missing := Edit.put dt1 (Fdt.word dt1 12 + Fdt.word dt1 764) 120

example : (Fdt.parse missing).map (fun t => (t.children.filter (·.named "cpu")).map fun cpu =>
    ((cpu.get "riscv,isa-extensions").isSome,(cpu.get "riscv,isa").isSome)) =
    some [(false,false)] := by kernel_rfl

example : Runtime.discover missing = some ⟨⟨0x80000000,2^27⟩,[0]⟩ := by kernel_rfl

check_isa_properties missing as selectedFileISA, selectedFileValid

theorem isa : FeatureProof image missing (Classical.choose selectedFileValid) selectedFileISA.masks :=
  Classical.choose_spec selectedFileValid

example : (propose missing).any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by
  kernel_rfl

example : selectedFileISA.direct = 0 ∧ selectedFileISA.cached = 0 ∧ selectedFileISA.book = [] :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
example : selectedFileISA.masks = Feature.Masks.initial := by kernel_rfl
example : selectedFileISA.masks ≠ ⟨0,0⟩ := by decide +kernel

run_cmd M0.Regression.audit [``isa]

end M0.MissingIsaChecks
