import M0.Runtime.Kspace.Pool.LocalTake.Spec
import M0.Runtime.Kspace.Pool.LocalTake.Distribute
import M0.Runtime.Kspace.Pool.Detach.Stored
import M0.Runtime.Kspace.Pool.Transfer.Global.Layout

/-! Bound all writes before the selected block is returned. The two
small temporary regions lie strictly below the register saves. -/
namespace M0.Runtime.Kspace.Pool.LocalTake
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {b : BootConfig} {s t u : State} {a base : PAddr} {d req k : Nat}
    {xs : List PAddr} {r : RegMap} {g l : Model} {m n o : Memory}

theorem Effect.trans (one : Effect base d m n) (two : Effect base d n o) :
    Effect base d m o :=
  ⟨one.toShape.trans two.toShape,fun w ok => two.keep (one.keep w ok) ok⟩

theorem detachEffect {id : PAddr} (plan : Plan b) (start : Detach.Ready b s req k a xs id base 18)
    (post : Detach.Post b s t req k a xs id base) : Effect base d s.mem t.mem := by
  refine ⟨post.effect.toShape,?_⟩
  intro q len v word ok
  exact post.shared plan start word ok.2.2.2.1 ok.2.2.2.2

theorem divideEffect (plan : Plan b)
    (start : Divide.Ready b s a (Stack.addr d) req k l base 18)
    (post : Divide.Post b s t a (Stack.addr d) req k l base 18) : Effect base d s.mem t.mem := by
  refine ⟨post.effect.toShape,?_⟩
  intro q len v word ok
  exact post.early plan start word ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2

theorem totalSep {q : PAddr} {len : Nat} (tbl : Insertion.Table base 18)
    (sep : apart (physical base) (Insertion.bytes 18) q len) :
    apart (Insertion.totalPA base 18) 8 q len := by
  rw [apart,tbl.last]
  unfold apart Insertion.bytes at sep
  omega

theorem debitEffect {split total} (plan : Plan b) (tbl : Insertion.Table base 18)
    (start : Finish.Ready b s split req a (Stack.addr d) total base 18)
    (done : Finish.Post b s t req a (Stack.addr d) total base 18) : Effect base d s.mem t.mem := by
  refine ⟨done.shape,?_⟩
  intro q len v word ok
  exact done.keep word (totalSep tbl ok.2.2.2.1)
    (.inr (Nat.le_trans ok.2.2.2.2 (start.frame.afterDataAt plan 5 (by decide)))) ok.1

namespace Ready
variable (h : Ready b s r d req k a xs base g l)
include h

theorem drop : Finish.Drop.Layout (Stack.addr d) :=
  (Transfer.Global.dropLayout d h.aligned (Nat.le_trans (Nat.le_add_right d 192) h.below) h.enough).1

theorem split : Split.Layout (Stack.addr d) :=
  (Transfer.Global.splitLayout d h.aligned h.below).1

theorem safe : Finish.At.Safe base 18 :=
  ⟨totalSep h.detach.table h.separate.destructor,totalSep h.detach.table h.separate.callback⟩

theorem outside {q : PAddr} {len : Nat} (sep : apart (physical base) (Insertion.bytes 18) q len)
    (fixed : initStackPA.toNat + initStackSize ≤ q.toNat ∧ apart ListId.counter 8 q len ∧
      q.toNat+len ≤ Input.Tail.apPA.toNat := by decide +kernel) : Outside base d q len := by
  obtain ⟨drop,spill⟩ := Transfer.Global.beforeShared (len := len) h.aligned h.enough h.below fixed.1
  exact ⟨drop,spill,fixed.2.1,sep,fixed.2.2⟩

theorem dispatchAfter (e : Effect base d s.mem n) : Finish.Dispatch n :=
  ⟨e.keep h.dispatch.destructor (h.outside h.separate.destructor),
    e.keep h.dispatch.callback (h.outside h.separate.callback)⟩

theorem trackAfter (e : Effect base d s.mem n) : Track.Published (Track.region b) n := by
  have loc : trackingStartPA.toNat = trackingPA.toNat + 8 := by decide +kernel
  have sep := h.separate.track
  exact ⟨e.keep h.pub.beginAt (h.outside (by unfold apart at sep ⊢; omega)),
    e.keep h.pub.endAt (h.outside (by unfold apart at sep ⊢; omega))⟩

theorem savedAfter (e : Effect base d s.mem n) :
    Callee.Frame.Saved Miss.Frame.frameSize (r.get 2 + Miss.frameShift) r n := by
  have old := h.saved.saved
  rw [h.stack] at old ⊢
  obtain ⟨layout,first⟩ := Transfer.allocationLayout d h.aligned h.below
  have hi := h.below
  have pop := (Transfer.Global.dropLayout d h.aligned (by omega) h.enough).2
  have spill := (Transfer.Global.splitLayout d h.aligned hi).2
  intro i hit
  have bounds := of_decide_eq_true (List.all_eq_true.mp layout.bounds _
    (List.mem_map_of_mem (f := fun j : BitVec 5 × BitVec 12 =>
      Stack.addr d + j.2.signExtend 64) hit))
  refine ⟨(old i hit).1,e.keep (old i hit).2 ?_⟩
  have above := h.detach.table.above
  have high : initStackPA.toNat + initStackSize ≤ initRoPA.toNat := by decide +kernel
  have ids : initRoPA.toNat ≤ ListId.counter.toNat := by decide +kernel
  have low : initRoPA.toNat ≤ Input.Tail.apPA.toNat := by decide +kernel
  exact ⟨.inl (by omega),.inl (by omega),.inr (by omega),.inr (by omega),by omega⟩

end Ready
end M0.Runtime.Kspace.Pool.LocalTake
