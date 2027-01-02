import Verification.M0.Regression.ISAString

/-! Repeated ISA strings use a single checked scan. Each visit still
checks the actual slice and mask before returning to the caller. -/
namespace M0.VirtualQueries.ISAString
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

check_isa_properties dt2 as pair, pairValid

theorem repeated :
    pair.book.length = 1 ∧ pair.cached = 2 ∧ pair.direct = 0 ∧ pair.masks = one.masks :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

run_cmd M0.Regression.audit [``pairValid,``repeated]

end M0.VirtualQueries.ISAString
