import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Spec
import M0.Runtime.Metadata.Borrow.Captured.Extensions
import M0.Runtime.Metadata.Borrow.Leaf.Spec
import M0.Runtime.Metadata.Borrow.PageEntry.Link

/-! Match the direct-mapping item to the existing leaf encoder. The
full extension word and the once-cell status come from the caller.
No fixed value of the hardware A/D policy is required. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Encode
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u : State} {d : Nat} {limit word : PAddr} {m : Memory}

structure ISA (m : Memory) (word : PAddr) : Prop where
  armed : Word m (KA.highPA KA.isaExtensions + 16) 4 2
  mask : Word m (KA.highPA KA.isaExtensions + 8) 8 word

theorem ISA.ofExtensions (h : Captured.Extensions m) : ∃ word, ISA m word := by
  obtain ⟨x,w⟩ := h.mask
  exact ⟨x,h.ready,w⟩

structure Spill (s : State) (d : Nat) : Prop where
  low : legal (Borrow.Encode.localSP s.regs) 8 imageBank = true
  high : legal (Borrow.Encode.savedRA s.regs) 8 imageBank = true
  first : Has s.mem (Borrow.Encode.slot s.regs) 8
  last : Has s.mem (Borrow.Encode.link s.regs) 8
  adjacent : (Borrow.Encode.link s.regs).toNat = (Borrow.Encode.slot s.regs).toNat + 8
  endAt : (Borrow.Encode.link s.regs).toNat + 8 = initStackPA.toNat + Setup.depth d

theorem spill (room : Cursor.Room d) (lower : 320 ≤ d) (out : Item.Post u s d limit) :
    Spill s d := by
  have upper := room.upper
  have al := room.aligned
  have first := Slots.slot (d-320) (by omega) (by omega)
  have last := Slots.slot (d-320+8) (by omega) (by omega)
  have sp : Borrow.Encode.localSP s.regs = Stack.addr (d-320) := by
    rw [Borrow.Encode.localSP,out.stack,Setup.sp]
    have lo : 16 ≤ Setup.depth d := by unfold Setup.depth; omega
    have eq : Setup.depth d - 16 = d-320 := by unfold Setup.depth; omega
    exact (Stack.minus lo).trans (congrArg Stack.addr eq)
  have link : Borrow.Encode.savedRA s.regs = Stack.addr (d-320+8) := by
    rw [Borrow.Encode.savedRA,sp,← Stack.plus]
    rfl
  constructor
  · rw [sp]; exact first.1.1
  · rw [link]; exact last.1.1
  · rw [Borrow.Encode.slot,sp]; exact out.space first.1.2
  · rw [Borrow.Encode.link,link]; exact out.space last.1.2
  · rw [Borrow.Encode.slot,Borrow.Encode.link,link,sp,last.2,first.2,Nat.add_assoc]
  have endAt : initStackPA.toNat + (d-320+8) + 8 = initStackPA.toNat + Setup.depth d := by
    unfold Setup.depth
    omega
  rw [Borrow.Encode.link,link]
  exact (congrArg (· + 8) last.2).trans endAt

theorem input (room : Cursor.Room d) (lower : 320 ≤ d) (post : Item.Post u s d limit)
    (armed : Word s.mem (physical (KA.isaExtensions + 16)) 1 2)
    (mask : Word s.mem (physical (KA.isaExtensions + 11)) 1 (Leaf.byte word)) :
    PageEntry.Ready s 0 (Leaf.byte word) := by
  have frame := spill room lower post
  have localRoom := Setup.Layout.localRoom ⟨room,by omega⟩
  have edit := Writes.store s.mem (Borrow.Encode.link s.regs) 8 (s.regs.get 1)
  have keep (i : Nat) {n : Nat} {x : BitVec (8*n)}
      (w : Read imageBank s.mem (Setup.sp d + BitVec.ofNat 64 i) n x)
      (small : i ≤ 16 := by decide) :
      Read imageBank (Borrow.Encode.saved s) (Setup.sp d + BitVec.ofNat 64 i) n x := by
    have pos := (Invoke.single localRoom post.space i (by omega)).offset
    exact ⟨w.1,edit.keep w.2 (.inl (Nat.le_trans (Nat.le_of_eq frame.endAt)
      (Nat.le_trans (by omega) (Nat.le_of_eq pos.symm))))⟩
  have high : (Borrow.Encode.link s.regs).toNat + 8 ≤ initStackPA.toNat + initStackSize := by
    have := localRoom.upper
    exact Nat.le_trans (Nat.le_of_eq frame.endAt) (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,by decide +kernel,frame.low,frame.high,
    frame.first,frame.last,frame.adjacent⟩
  · rw [post.arg]; exact keep 8 post.fields.tag
  · rw [post.arg,BitVec.add_assoc]; exact keep 9 post.fields.low
  · rw [post.arg,BitVec.add_assoc]; exact keep 10 post.fields.high
  · rw [post.arg,BitVec.add_assoc]; exact keep 11 post.fields.kind
  · rw [post.arg,BitVec.add_assoc]; exact keep 16 post.fields.page
  · exact ⟨by decide +kernel,edit.keep armed (.inl (Nat.le_trans high (by decide +kernel)))⟩
  exact ⟨by decide +kernel,edit.keep mask (.inl (Nat.le_trans high (by decide +kernel)))⟩

end M0.Runtime.Kspace.Table.DirectMap.PTE.Encode
