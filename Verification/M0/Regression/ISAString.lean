import Verification.M0.Mixed
import Verification.M0.Regression.Audit
import Verification.M0.Search.Virtual
import Verification.M0.Fixtures

/-! Recompute the entire one-hart ISA path. The proof receives only
the caller phases and expected masks. Its scan book is empty. -/
namespace M0.VirtualQueries.ISAString
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "check_isa_properties " src:ident " as " p:ident ", " h:ident : command => do
  let (_,used) ← selectedProof src p h
  let info ← getConstInfo (← resolveGlobalConstNoOverload p)
  unless used && info.type.isConstOf ``SkipFeature.Direct.Schedule do
    throwError "Expected a structural ISA schedule"

check_isa_properties dt1 as one, checked

theorem direct :
    one.book = [] ∧ one.direct = 1 ∧ one.cached = 0 ∧ one.masks = Feature.Masks.reference :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem counts : one.measure image dt1 (proposalBudget dt1.size) (extensions.target dt1) =
    some ⟨200,842⟩ := checkedSchedule.2

run_cmd M0.Regression.audit [``checked,``direct,``counts,``SkipFeature.Direct.verified,
  ``SkipFeature.Direct.Schedule.selected,``Segments.reached]

end M0.VirtualQueries.ISAString
