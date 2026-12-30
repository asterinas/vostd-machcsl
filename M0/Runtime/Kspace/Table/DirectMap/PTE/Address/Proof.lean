import M0.Runtime.Kspace.Table.DirectMap.PTE.Address.Spec
import M0.Runtime.Kspace.Table.AllocEntry.Install.Prepare

/-! The installation of a child table and the replacement of a
leaf use opposite operand orders for the final ADD. The index
shift and the descriptor-to-page calculation are identical. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Address
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s t u : State} {i : Nat} {a : PAddr}

open Table.Enter (ord offset)

def result (s : State) (a : PAddr) (i : Nat) : State :=
  let r := ((s.regs.set 11 (Slot.va a 0)).set 12 (ord i)).set 13 15
  let r := ((r.set 11 (Slot.va a 0 >>> 6)).set 12 (offset i)).set 13 Clear.delta
  let r := (r.set 12 (offset i + Clear.delta)).set 11 ((Slot.va a 0 >>> 6) <<< 12)
  ⟨r.set 11 (direct (wordAt a i)),put (physical (s.regs.get 8 + 8)) 8 (s.regs.get 10) s.mem⟩

theorem execute (h : Ready s a i) :
    Early.run entry s sites imageBank = some (storePC,result s a i) := by
  have addr : ((Slot.va a 0 >>> 6) <<< 12) + (offset i + Clear.delta) =
      direct (wordAt a i) := by
    rw [BitVec.add_comm]
    exact AllocEntry.Install.address h.aligned i
  apply Instruction.link (ops := rv_ops% sites) (by kernel_rfl)
  erw [Segment.deref h.guard,PadIntegral.load (op := .ld) h.index,PadIntegral.literal 15,
    Segment.shr (Slot.va a 0 >>> 6),Segment.shl (offset i) (by exact AllocEntry.Install.shift i),
    Segment.shl Clear.delta,Segment.add (offset i + Clear.delta),
    Segment.shl ((Slot.va a 0 >>> 6) <<< 12),
    Segment.store (op := .sd) h.copy h.slot (s.regs.get 10),
    Segment.add (direct (wordAt a i)) (by exact addr)]
  kernel_rfl

theorem post (h : Ready s a i) : Post s (result s a i) a i := by
  refine ⟨rfl,rfl,?_,⟨h.copy,same h.slot (s.regs.get 10)⟩,
    Writes.store s.mem (physical (s.regs.get 8 + 8)) 8 (s.regs.get 10)⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [result,RegMap.get,RegMap.set,ite_eq_right hk.1,ite_eq_right hk.2.1,
    ite_eq_right hk.2.2]

end M0.Runtime.Kspace.Table.DirectMap.PTE.Address
