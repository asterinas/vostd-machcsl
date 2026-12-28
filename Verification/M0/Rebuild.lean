import M0.Safety.Reconstruct
import Verification.M0.TablePlan

/-! Relate a raw DTB and all encodings of its hardware assignment
by their checked launch proposals. Each execution result concerns the
actual bytes passed to that launch. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

variable {src tree : File} (t : CpuTable src)
    (u : Uniform image src) (valid : t.Valid)
    {wanted reserve : Option Nat}

include u valid in
/-- The two files may differ on every editable device property.
No assignment of RAM, enabled slots or hart IDs is fixed here. -/
theorem rebuild_plan (clear : t.reportClear) (accepted : t.accepts tree = true)
    (xs : List (Payloads.Update src)) :
    propose (t.rebuild tree xs) wanted reserve = propose tree wanted reserve ∧
    propose tree wanted reserve =
      some (planFor src ((t.recover tree).resources t.rows.length) wanted reserve) := by
  obtain ⟨_,size,_,read,_⟩ := t.rebuild_eq u valid clear accepted xs
  have bytes := (Agreement.check (Bool.and_eq_true_iff.mp accepted).1).size
  have old := t.external u valid accepted
  constructor
  · rw [propose_of_read (read.trans old) (size.trans bytes),propose_of_read old bytes]
  rw [t.recover_resources]
  exact propose_of_read old bytes _ _

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

include u valid in
theorem rebuild_results (clear : t.reportClear) (accepted : t.accepts tree = true)
    (xs : List (Payloads.Update src)) :
    let answer := some (planFor src ((t.recover tree).resources t.rows.length) wanted reserve)
    Result (GF := GF) tree wanted reserve answer ∧
    Result (GF := GF) (t.rebuild tree xs) wanted reserve answer := by
  obtain ⟨same,eq⟩ := rebuild_plan t u valid (wanted := wanted) (reserve := reserve)
    clear accepted xs
  have external := BootFile.of_profile u ((t.accepts_iff u valid).mp accepted)
  have rebuilt : BootFile (t.rebuild tree xs) := BootFile.of_profile u
    (u.patched (t.compatible _ u valid) xs)
  dsimp only
  rw [← eq]
  exact ⟨external.result,by rw [← same]; exact rebuilt.result⟩

end M0.FileChecks
