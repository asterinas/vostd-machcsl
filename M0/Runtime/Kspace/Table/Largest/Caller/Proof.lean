import M0.Runtime.Kspace.Table.Largest.Caller.Spec

/-! The four header stores use the same slots as the direct-map copy.
Their tag register and the subsequent call sequence are different. -/
namespace M0.Runtime.Kspace.Table.Largest.Caller
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n tag w x y : PAddr} {d o : Nat}

def overflow (last n : PAddr) : PAddr := if last.ult n then 1 else 0

theorem mask (last n : PAddr) : (overflow last n + (-1)) &&& n = amount last n := by
  unfold overflow amount fits
  cases last.ult n
  · change BitVec.allOnes 64 &&& n = n
    exact BitVec.allOnes_and
  change 0#64 &&& n = 0
  exact BitVec.zero_and

def loaded (s : State) (n w x y : PAddr) :=
  let t := ((s.set 10 w).set 11 x).set 12 y
  let flag := overflow (s.regs.get 18) n
  (t.set 13 flag).set 13 (flag + (-1))

def placed (s : State) (d : Nat) (n tag w x y : PAddr) : State :=
  ⟨(loaded s n w x y).regs,install s.mem (DirectMap.header d tag w x y)⟩

def called (s : State) (d : Nat) (pa va n tag w x y : PAddr) :=
  let t := (placed s d n tag w x y).set 13 (amount (s.regs.get 18) n)
  let t := ((t.set 10 (Stack.addr d + 8)).set 11 va).set 12 pa
  (t.set 1 (PcRel.upper callPC Largest.entry)).set 1 returnPC

variable (h : Ready s d pa va n tag w x y)
include h

theorem writable : CanStore s.mem (DirectMap.header d tag w x y) :=
  StackStores.ready _ h.space (DirectMap.area h.room).ready

theorem reload : Early.run entry s load imageBank = some (savePC,loaded s n w x y) := by
  apply Instruction.link (ops := rv_ops% load) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) h.first (by exact congrArg (· + 160) h.stack),
    PadIntegral.load (op := .ld) h.second (by exact congrArg (· + 168) h.stack),
    PadIntegral.load (op := .ld) h.third (by exact congrArg (· + 176) h.stack),
    Steps.alu (overflow (s.regs.get 18) n) (by
      change (if (s.regs.get 18).ult (s.regs.get 20) then (1 : PAddr) else 0) = _
      rw [h.bytes]; rfl),
    Steps.addi (overflow (s.regs.get 18) n + (-1))]
  rfl

theorem write : Early.run savePC (loaded s n w x y) save imageBank =
    some (setupPC,placed s d n tag w x y) := by
  have slots := writable h
  unfold DirectMap.header at slots
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [Segment.save slots (by exact congrArg (· + 48) h.stack) (by exact h.flag),
    Segment.save slots.tail (by exact congrArg (· + 56) h.stack),
    Segment.save slots.tail.tail (by exact congrArg (· + 64) h.stack),
    Segment.save slots.tail.tail.tail (by exact congrArg (· + 72) h.stack)]
  rfl

theorem setup : Early.run setupPC (placed s d n tag w x y) args imageBank =
    some (Largest.entry,called s d pa va n tag w x y) := by
  apply Instruction.link (ops := rv_ops% args) (by kernel_rfl)
  erw [Segment.mask (amount (s.regs.get 18) n) (by
      change (overflow (s.regs.get 18) n + (-1)) &&& s.regs.get 20 = _
      rw [h.bytes,mask]),
    Steps.addi (Stack.addr d + 8) (by exact congrArg (· + 8) h.stack),
    PadIntegral.move va (by exact h.base),PadIntegral.move pa (by exact h.start),
    PadIntegral.core 1 (PcRel.upper callPC Largest.entry)]
  kernel_rfl

theorem execute : Early.run entry s sites imageBank = some (Largest.entry,called s d pa va n tag w x y) :=
  Early.run_chain (Early.run_chain (reload h) (write h)) (setup h)

theorem post : Post s (called s d pa va n tag w x y) d pa va n tag w x y := by
  obtain ⟨writes,init⟩ := DirectMap.putHeader (t := called s d pa va n tag w x y) h.room
    (writable h) (Writes.refl _ _ _)
  exact ⟨h.stack,fun ok => writes.has (h.space ok),rfl,rfl,rfl,rfl,rfl,rfl,rfl,init,writes⟩

end M0.Runtime.Kspace.Table.Largest.Caller
