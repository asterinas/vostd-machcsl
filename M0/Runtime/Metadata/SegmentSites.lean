import M0.Runtime.Metadata.SegmentKind
import M0.Runtime.Early.EarlyCheck

/-! The five segment constructors have identical encodings at many
offsets. Reuse the decoded row and action there, recheck the fetch
address and keep each relocated PC in the ELF window obligations. -/
namespace M0.Runtime.Metadata.SegmentKind
open MachCSL M0.Early M0.Mapped

set_option maxRecDepth 32768
set_option maxHeartbeats 400000

def atKind (k : SegmentKind) (xs : List Site)
    (ok : ∀ v : SegmentKind,
      xs.all (fun x => decide (fetchOK (v.base + (x.pc - Claim.fromUnused)))) = true :=
      by intro v; cases v <;> decide +kernel) : List Site :=
  xs.attach.map fun i =>
    ⟨k.base + (i.val.pc - Claim.fromUnused),i.val.act,i.val.row,i.val.decoded,
      by
        have valid := List.all_eq_true.mp (ok k) i.val i.property
        rw [decide_eq_true_eq] at valid
        exact valid⟩

end M0.Runtime.Metadata.SegmentKind
