import M0.Runtime.FrameAllocator.PushFront.Effects

/-! Recover the final contents of the list and its only descriptor
as well as the two allocator counters. -/
namespace M0.Runtime.FrameAllocator.PushFront
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

variable {b : BootConfig} {r : RegMap} {s t : State} {lo : PAddr} {k : Nat} {id total : PAddr}

theorem singleton (l : Layout b lo k) (h : Tagged b r s t lo k id total) :
    Singleton b (counted b lo k id total t).mem lo k id total := by
  have empty := h.ready.vacant
  have owned := h.ready.owned
  have shape := linkedShape l t id
  have setTag := Shape.put t.mem (Slot.pa b lo 7) 8 id
  have withFirst := Shape.put (withTag b lo id t.mem) (field k 0) 8 (Unused.cursor lo)
  have pos7 := l.position 7
  have pos24 : (field k 24).toNat = (slot k).toNat + 24 := l.location 24
  have edge := l.below
  have upper := l.upper
  have generated : ListId.counter.toNat + 8 ≤ totalPA.toNat := by decide +kernel
  have endId := l.beforeTotal 24
  have left := l.counter
  have retain {off x : PAddr} (ok : off ∈ [0,8,24]) (sep : apart 16 8 off 8)
      (word : Word (withTail b lo k id t.mem) (field k off) 8 x) :
      Word (counted b lo k id total t).mem (field k off) 8 x := by
    have valid : off ∈ [0,8,16,24] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ok ⊢
      exact ok.imp_right (fun a => a.imp_right .inr)
    apply countKeep _ (l.pair 16 off (by decide) valid sep) (.inr (l.beforeTotal off valid))
    exact (linksEdit l _).keep word (.inr (l.before off 0 valid))
  have top := postPublish l t.mem id
  refine ⟨retain (by decide) (by decide) ?_,retain (by decide) (by decide) ?_,?_,?_,?_,?_,?_,?_,
    middle l owned.order (by decide) (by decide),?_,middle l owned.ref (by decide) (by decide),
    middle l owned.vtable (by decide) (by decide)⟩
  · exact other (same (setTag.has ⟨_,empty.head⟩) (Unused.cursor lo)) (l.pair 8 0) _
  · exact same (withFirst.has (setTag.has ⟨_,empty.tail⟩)) _
  · exact other (same (shape.has ⟨_,empty.length⟩) 1) (.inr (l.beforeTotal 16)) _
  · apply countKeep _ (l.pair 16 24) (.inr endId)
    exact linkedKeep l (p := field k 24) empty.id (.inl (by omega)) (by omega)
  · exact same ((shape.has ⟨_,empty.total⟩).put _ _ _) _
  · apply countKeep _ (.inr (l.afterCounter 16)) (.inr generated)
    exact linkedKeep l h.ready.counter (.inr left) (by omega)
  · apply descriptor l _ (by decide)
    exact other (same (top.has ⟨_,owned.first⟩) 0) (l.cells 1 0) _
  · apply descriptor l _ (by decide)
    exact same ((top.has ⟨_,owned.second⟩).put _ _ _) _
  apply descriptor l _ (by decide)
  apply (linksEdit l _).keep _ (.inl (by omega))
  apply (publishEdit l _ id).keep _ (.inl (by omega))
  exact same ⟨_,owned.tag⟩ id

end M0.Runtime.FrameAllocator.PushFront
