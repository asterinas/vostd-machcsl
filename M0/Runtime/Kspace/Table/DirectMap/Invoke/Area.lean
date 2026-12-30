import M0.Runtime.Kspace.Table.DirectMap.Invoke.Next.Spec
import M0.Runtime.Kspace.Pool.Transfer.Global.Layout
import M0.Runtime.Metadata.Borrow.Segment.Subword

/-! Justify the mixed-width stores from the caller's stack frame.
Only the flags field needs the two-byte alignment check. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Invoke
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u : State} {d : Nat} {limit : PAddr} {l : Depth} {m n : Memory}

open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

structure Field (m : Memory) (d off len : Nat) : Prop where
  ok : legal (Stack.addr d + BitVec.ofNat 64 off) len imageBank = true
  space : Has m (physical (Stack.addr d + BitVec.ofNat 64 off)) len
  offset : (physical (Stack.addr d + BitVec.ofNat 64 off)).toNat =
    initStackPA.toNat + (d + off)

variable (room : Cursor.Room d) (space : Walk.StackSpace m)
include room space

theorem single (off : Nat) (small : off ≤ 216 := by decide) : Field m d off 1 := by
  have := room.upper
  have slot := byte (d+off) (by omega)
  rw [← Stack.plus] at slot
  exact ⟨slot.1,Segment.narrow (space slot.2.1) (by decide),slot.2.2⟩

theorem double : Field m d 210 2 := by
  have := room.upper
  have slot := byte (d+210) (by omega)
  rw [← Stack.plus] at slot
  refine ⟨?_,Segment.narrow (space slot.2.1) (by decide),slot.2.2⟩
  have one := slot.1
  have bounds : initStackPA.toNat % 8 = 0 ∧
      initStackPA.toNat + initStackSize ≤ imageBank.limit := by decide +kernel
  have top := (room.slot 0).1.1
  rw [BitVec.add_zero] at top
  have := room.aligned
  simp only [legal,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,RamBank.contains] at top one ⊢
  have pos := slot.2.2
  refine ⟨⟨⟨one.1.1.1,?_⟩,?_⟩,one.2.1,?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · omega
  omega

theorem full : Field m d 216 8 :=
  ⟨(room.slot 216).1.1,space (room.slot 216).1.2,(room.slot 216).2⟩

end M0.Runtime.Kspace.Table.DirectMap.Invoke
