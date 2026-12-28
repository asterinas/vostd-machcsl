import M0.Certificates.Family.Restricted.Link

/-! A representative with a nonempty ISA scan can certify a template
with no enabled CPUs. The agreement check preserves immutable bytes,
and each target CPU still has to be authorized by the representative. -/

namespace M0.Runtime.Reloc.Family.Restricted
open MachCSL Feature.Canonical

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

variable {img : Image} {base src : File} {extra : List Nat}

/-- Retain exactly the permissions that the new source cannot infer
from its active slots. No choice of target is fixed here. -/
def restored (base src : File) (extra : List Nat) : List Nat :=
  (offsets base).filter fun i => !Raw.on src i && (Raw.on base i || extra.contains i)

/-- A transfer can also deactivate every slot. The conclusion remains
conditional on a nonempty target, as required by `Certifies`. -/
theorem Profile.rebase (u : Profile img base extra)
    (ok : accepts base src extra = true)
    (mask : scanMask src = scanMask base) (same : offsets src = offsets base) :
    Profile img src (restored base src extra) := by
  intro dt chosen
  apply u
  have raw := Raw.compatible_trans (Bool.and_eq_true_iff.mp ok).1 mask
    (Bool.and_eq_true_iff.mp chosen).1
  refine Bool.and_eq_true_iff.mpr ⟨raw,List.all_eq_true.mpr ?_⟩
  intro i hi
  by_cases on : Raw.on dt i = true
  · simp only [on,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem]
    rcases enabled chosen (same.symm ▸ hi) on with active | added
    · exact enabled ok hi active
    · have h := (Bool.and_eq_true_iff.mp (List.mem_filter.mp added).2).2
      rwa [Bool.or_eq_true,List.contains_iff_mem] at h
  · simp [Bool.eq_false_iff.mpr on]

end M0.Runtime.Reloc.Family.Restricted
