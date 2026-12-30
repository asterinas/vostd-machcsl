import M0.Runtime.Kspace.Table.AllocEntry.Claimed.Spec
import M0.Runtime.Kspace.Pool.Transfer.Global.Layout
import Batteries.Tactic.OpenPrivate

/-! The same sixteen bytes serve first as the descriptor result,
then as PteScalar input. Only the bytes initialized by each function
are read. Keep both disjoint from the register-save area. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Claimed
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Pool.Transfer (Slots)
open private M0.Runtime.Kspace.Pool.Transfer.Global.byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {d : Nat} {m : Memory}

structure StackOK (d : Nat) : Prop where
  dst : Slots.valid (dest d)
  half : legal (dest d) 2 imageBank = true
  tag : legal (dest d) 1 imageBank = true
  err : legal (dest d+1) 1 imageBank = true
  second : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical (dest d+1)) 8 = true
  ptr : Slots.valid (dest d+8)
  start : (physical (dest d)).toNat = initStackPA.toNat + (d+8)
  secondPos : (physical (dest d+1)).toNat = (physical (dest d)).toNat + 1
  last : (physical (dest d+8)).toNat = (physical (dest d)).toNat + 8
  low : (physical (dest d)).toNat + 16 ≤ M0.Runtime.Input.Tail.apPA.toNat

theorem stackOK (room : Room d) : StackOK d := by
  have align := room.aligned
  have bound := room.upper
  have dst := Slots.slot (d+8) (by omega) (by omega)
  have tag := M0.Runtime.Kspace.Pool.Transfer.Global.byte (d+8) (by omega)
  have err := M0.Runtime.Kspace.Pool.Transfer.Global.byte (d+8+1) (by omega)
  have ptr := Slots.slot (d+8+8) (by omega) (by omega)
  rw [← Stack.plus] at tag dst
  rw [← Stack.plus,← Stack.plus] at err ptr
  refine ⟨dst.1,?_,tag.1,err.1,err.2.1,ptr.1,dst.2,?_,?_,?_⟩
  · have ok : legal (dest d) 8 imageBank = true := dst.1.1
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,RamBank.contains] at ok ⊢
    exact ⟨⟨⟨ok.1.1.1,by omega⟩,by omega⟩,ok.2.1,by omega⟩
  · exact err.2.2.trans (by rw [show (physical (dest d)).toNat = _ from dst.2]; omega)
  · exact ptr.2.trans (by rw [show (physical (dest d)).toNat = _ from dst.2]; omega)
  have limit : initStackPA.toNat + initStackSize ≤ M0.Runtime.Input.Tail.apPA.toNat := by decide +kernel
  rw [show (physical (dest d)).toNat = _ from dst.2]
  omega

theorem StackOK.output (h : StackOK d) (space : Walk.StackSpace m) : Resolve.Output (dest d) m :=
  ⟨h.tag,h.err,h.ptr.1,Segment.narrow (space h.dst.2) (by decide),
    Segment.narrow (space h.second) (by decide),space h.ptr.2,h.secondPos,h.last⟩

end M0.Runtime.Kspace.Table.AllocEntry.Claimed
