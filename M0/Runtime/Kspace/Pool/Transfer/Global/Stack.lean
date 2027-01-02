import M0.Runtime.Kspace.Pool.Transfer.Global.Spec

/-! Register saves occupy offsets 88 through 191. The split uses
offsets 8 through 31, and the drop frame is completely below SP.
These bounds also protect the caller's guard and older frames. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Global
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {m : Model} {s u t : State} {d req k : Nat} {n n' : Memory}

theorem early (edit : Writes n n' initStackPA initStackSize)
    {q len x} (word : Word n q len x) (low : initStackPA.toNat + initStackSize ≤ q.toNat := by decide +kernel) :
    Word n' q len x :=
  edit.keep word (.inl low)

theorem stackBuckets (p : Plan b) (old : Stock.Buckets b n m)
    (edit : Writes n n' initStackPA initStackSize) : Stock.Buckets b n' m := by
  refine old.transport (Nat.le_refl _) (early edit old.source) (early edit old.amount)
    ?_ (fun _ _ frame => Lists.Copy.via p frame edit)
  intro j small off x word ok
  exact early edit word (Nat.le_trans (by decide +kernel) (Lists.fieldBounds small ok).1)

theorem stackInterior {a} (p : Plan b) (prev : Split.Interior b n a k)
    (edit : Writes n n' initStackPA initStackSize) : Split.Interior b n' a k :=
  ⟨prev.toBlock,fun frame lo hi => Lists.Copy.cell (Lists.Copy.via p frame edit)
    (prev.free frame lo hi)⟩

namespace Ready
variable (h : Ready b m d req s)
include h

theorem layout : Success.Layout (ptr d) := by
  have := h.depth
  have := h.high
  have := h.aligned
  exact ⟨(dropLayout (d-192) (by omega) (by omega) (by omega)).1,
    (splitLayout (d-192) (by omega) (by omega)).1⟩

theorem outside {q : PAddr} {len : Nat} (ok : Shared q len) :
    Success.OutsideAt (ptr d) q len := by
  have := h.depth
  have := h.high
  have := h.aligned
  obtain ⟨drop,spill⟩ := beforeShared (d := d-192) (len := len)
    (by omega) (by omega) (by omega) ok.1
  exact ⟨drop,spill,ok.2⟩

theorem above {q : PAddr} {len : Nat} (lo : initStackPA.toNat + (d-192+32) ≤ q.toNat)
    (hi : q.toNat + len ≤ initStackPA.toNat + initStackSize) :
    Success.OutsideAt (ptr d) q len := by
  have := h.depth
  have := h.high
  have := h.aligned
  have pop := (dropLayout (d-192) (by omega) (by omega) (by omega)).2
  have spill := (splitLayout (d-192) (by omega) (by omega)).2
  unfold ptr
  exact ⟨.inl (by omega),.inl (by omega),.inr (Nat.le_trans hi (by decide +kernel)),
    .inr (Nat.le_trans hi (by decide +kernel)),Nat.le_trans hi (by decide +kernel)⟩

theorem saved (start : Selected s u d req k) (edit : Success.Effect u.mem t.mem (ptr d)) :
    Callee.Frame.Saved Miss.Frame.frameSize (ptr d) s.regs t.mem := by
  intro i hit
  have bounds := of_decide_eq_true (List.all_eq_true.mp h.frame.1.bounds _
    (List.mem_map_of_mem (f := fun j : BitVec 5 × BitVec 12 =>
      ptr d + j.2.signExtend 64) hit))
  have pos := h.frame.2
  have := h.high
  have := h.low
  exact ⟨(start.saved i hit).1,edit.keep (start.saved i hit).2 (h.above (by omega) (by omega))⟩

theorem caller (start : Selected s u d req k) (edit : Success.Effect u.mem t.mem (ptr d)) :
    Caller.Effect s.mem t.mem d := by
  have := h.low
  exact start.effect.trans ⟨edit.toShape,fun old lo hi => edit.keep old (h.above (by omega) hi)⟩

theorem runSelect :
    ∃ t, Route selectSites KA.globalAllocChunk s (exitSearch (GlobalSearch.selected m req)) t ∧
      Selected s t d req (GlobalSearch.selected m req) := by
  obtain ⟨t,run,post⟩ := select h.toInput (fun i _ hi => (h.lists.bucket i hi).length)
    (GlobalSearch.selected_spec m h.small)
  refine ⟨t,run.grow (List.append_subset.mpr ⟨fun _ hit => List.mem_append_left _ hit,?_⟩),post⟩
  unfold inspectFor
  split
  · exact fun _ hit => List.mem_append_right _ hit
  exact fun _ hit => List.mem_append_right _ (List.mem_append_right _ hit)

end Ready
end M0.Runtime.Kspace.Pool.Transfer.Global
