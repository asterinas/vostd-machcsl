import M0.Runtime.FrameAllocator.Drain.Result

/-! Transport the classification of *every* descriptor to a later
checkpoint. Preserving the layout lets us recover old words from new
reads and hence transport both directions of the classification. -/
namespace M0.Runtime
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Pools
open FrameAllocator Report

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {m n : Memory} {b : BootConfig} {a : PAddr} {c : Cursors}

theorem Allocation.Shape.present {k : Nat} (h : Shape m n) (old : Has n a k) : Has m a k := by
  have spans := h.spans
  clear h
  induction n generalizing m with
  | nil => obtain ⟨_,word⟩ := old; contradiction
  | cons x n ih =>
    cases m with
    | nil => contradiction
    | cons y m =>
      obtain ⟨base,len,bytes⟩ := x
      obtain ⟨addr,size,rest⟩ := y
      simp only [spanLayout,List.map_cons,List.cons.injEq,Prod.mk.injEq] at spans
      obtain ⟨⟨rfl,rfl⟩,eq⟩ := spans
      by_cases hit : (Span.mk base len bytes).covers a k = true
      · exact ⟨_,(head_word (s := ⟨base,len,rest⟩) hit).mpr rfl⟩
      obtain ⟨v,w⟩ := old
      obtain ⟨v',w'⟩ := ih ⟨v,(cons_word hit).mp w⟩ eq
      exact ⟨v',(cons_word (s := ⟨base,len,rest⟩) hit).mpr w'⟩

theorem FrameAllocator.Lists.Copy.reverse (h : Lists.Copy b m n a)
    (shape : Shape m n) : Lists.Copy b n m a := by
  intro j x now small
  obtain ⟨v,old⟩ := shape.present ⟨x,now⟩
  have same : v = x := (Prod.mk.inj (Option.some.inj ((h old small).symm.trans now))).1
  exact same ▸ old

theorem FrameAllocator.Drain.Final.transport (h : Drain.Final b c m)
    (shape : Shape m n) (keep : ∀ ⦃p⦄, Slot.Frame b p → Lists.Copy b m n p) : Drain.Final b c n := by
  constructor
  · intro addr frame kind
    have forward : Lists.Copy b m n addr := keep frame
    have back : Lists.Copy b n m addr := forward.reverse shape
    have eq := h.owned frame kind
    exact ⟨fun now => eq.mp (back.owned now),
      fun role => forward.owned (eq.mpr role)⟩
  · intro addr frame
    have forward : Lists.Copy b m n addr := keep frame
    have back : Lists.Copy b n m addr := forward.reverse shape
    have eq := h.unused frame
    exact ⟨fun now => eq.mp (back.cell now),
      fun role => forward.cell (eq.mpr role)⟩
  intro x left right parts
  have old := h.node parts
  have copy : Lists.Copy b m n x.addr := keep old.frame
  exact old.change (copy old.second (by decide)) (fun w ok _ => copy w ok)

end M0.Runtime
