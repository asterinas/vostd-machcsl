import M0.Runtime.FrameAllocator.Lists.Stored
import M0.Runtime.FrameAllocator.Probe.Spec

/-! A newly assigned ID cannot be found on any tracked frame.
For an existing list, failing the merge test is equivalent to
the buddy lying outside that order. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open PushFront (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

namespace Stored

variable {b : BootConfig} {m : Memory} {model : Model} {lo : PAddr} {k : Nat}
    (h : Stored b m model)
include h

theorem different {id : PAddr} (nz : id ≠ 0)
    (apart : ∀ j, j < 32 → Buddy.buddyAddr lo k ∈ model.heads j → model.tag j ≠ id) :
    Probe.Different b m lo k id := by
  intro frame
  by_cases hit : ∃ j, j < 32 ∧ Buddy.buddyAddr lo k ∈ model.heads j
  · obtain ⟨j,ok,mem⟩ := hit
    exact ⟨_,h.descriptor ok mem,apart j ok mem⟩
  exact ⟨_,h.outside frame (fun j ok mem => hit ⟨j,ok,mem⟩),Ne.symm nz⟩

theorem fresh (lo : PAddr) (k : Nat) : Probe.Different b m lo k model.source := by
  apply h.different h.issued.nonzero
  intro j ok _ eq
  have lt := h.issued.below j ok
  rw [eq] at lt
  exact Nat.lt_irrefl _ lt

theorem other (small : k < 32) (used : model.heads k ≠ [])
    (miss : Buddy.buddyAddr lo k ∉ model.heads k) :
    Probe.Different b m lo k (model.tag k) := by
  have nz : model.tag k ≠ 0 := fun eq => used ((h.issued.vacant k small).mpr eq)
  apply h.different nz
  intro j ok hit eq
  have same := h.issued.unique j k ok small eq nz
  exact miss (same ▸ hit)

theorem different_iff (small : k < 32) (used : model.heads k ≠ []) :
    Probe.Different b m lo k (model.tag k) ↔ Buddy.buddyAddr lo k ∉ model.heads k := by
  refine ⟨?_,h.other small used⟩
  intro diff hit
  obtain ⟨v,w,nz⟩ := diff (h.frame small hit)
  exact nz (congrArg Prod.fst (Option.some.inj (w.symm.trans (h.descriptor small hit))))

end Stored
end M0.Runtime.FrameAllocator.Lists
