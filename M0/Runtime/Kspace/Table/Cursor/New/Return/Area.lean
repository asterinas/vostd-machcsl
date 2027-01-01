import M0.Runtime.Kspace.Table.Cursor.New.Return.Spec
import M0.Runtime.Kspace.Pool.Transfer.Global.Layout
import M0.Runtime.Metadata.Borrow.Segment.Subword
import M0.Runtime.Kspace.Table.Cursor.New.Push

/-! A single stack bound suffices for the complete cursor, including
the two unaligned one-byte stores. The output cannot overlap the
cursor constructor's own 240-byte frame. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Return
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {r q : RegMap} {d : Nat} {source lo hi rank : PAddr} {m n : Memory}

open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

theorem slotOutput : output d = Stack.addr (d+208) := Stack.plus d 208

theorem addresses (q : RegMap) (source lo hi : PAddr) :
    (words q d source lo hi).map Prod.fst = (locks ++ suffix).map (Slots.addr (d+208)) := by
  unfold words first last Slots.addr
  rw [slotOutput]
  rfl

theorem lowAddress (q : RegMap) :
    (first q d).map Prod.fst = locks.map (Slots.addr (d+208)) := by
  unfold first Slots.addr
  rw [slotOutput]
  rfl

variable (layout : Layout d)
include layout

theorem area : Slots.Area (d+208) 0 104 (locks ++ suffix) := by
  have := layout.room.aligned
  have := layout.room.upper
  exact Slots.area _ _ _ _ (by omega) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem start : (physical (output d)).toNat = initStackPA.toNat + (d+208) :=
  (layout.room.slot 208).2

theorem short (i : Nat) (ok : i ≤ 105) :
    legal (output d + BitVec.ofNat 64 i) 1 imageBank = true ∧
    (Span.mk initStackPA initStackSize (fun _ => 0)).covers
      (physical (output d + BitVec.ofNat 64 i)) 8 = true ∧
    (physical (output d + BitVec.ofNat 64 i)).toNat = initStackPA.toNat + (d + 208 + i) := by
  rw [slotOutput,Stack.plus]
  have := layout.room.upper
  exact byte _ (by omega)

theorem cells (q : RegMap) (source lo hi : PAddr) (space : Walk.StackSpace m) :
    CanStore m (words q d source lo hi) := by
  refine StackStores.ready _ space ?_
  rw [addresses]
  exact (area layout).ready

theorem pointwise (q : RegMap) (source lo hi : PAddr) :
    ((words q d source lo hi).map Prod.fst).Pairwise Borrow.disjoint := by
  rw [addresses]
  exact (area layout).apart

theorem within (q : RegMap) (source lo hi : PAddr) :
    ((words q d source lo hi).map Prod.fst).all (fun v => decide
      ((physical (output d)).toNat ≤ (physical v).toNat ∧
      (physical v).toNat + 8 ≤ (physical (output d)).toNat + 104)) = true := by
  have bound := (area layout).bounds
  rw [Slots.first,show Stack.addr (d+208) + BitVec.ofNat 64 0 = output d from
    (BitVec.add_zero _).trans slotOutput.symm] at bound
  rw [addresses]
  exact bound

theorem footprint (m : Memory) (q : RegMap) (source lo hi : PAddr) :
    Writes m (install m (words q d source lo hi)) (physical (output d)) 104 :=
  StackStores.footprint _ _ _ _ (within layout q source lo hi)

theorem restoreSaved (w : Writes m n (physical (output d)) 106)
    (saved : Callee.Frame.Saved sizeBytes (sp d) r m) :
    Callee.Frame.Saved sizeBytes (sp d) r n := by
  have := start layout
  have := layout.top
  intro c hit
  have slot := saved c hit
  have bound := of_decide_eq_true (List.all_eq_true.mp layout.frame.bounds _
    (List.mem_map_of_mem hit))
  exact ⟨slot.1,w.keep slot.2 (.inr (Nat.le_trans bound.2 (by omega)))⟩

end M0.Runtime.Kspace.Table.Cursor.New.Return
