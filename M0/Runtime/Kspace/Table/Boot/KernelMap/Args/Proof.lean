import M0.Runtime.Kspace.Table.Boot.KernelMap.Args.Spec

/-! Rebuild the four-word header in front of the memcpy suffix. The
kernel call forwards the size unchanged and uses its own output offset. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelMap.Args
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

variable {s t u v : State} {pa va n tag w x y : PAddr} {d : Nat}

def loaded (s : State) (w x y : PAddr) := ((s.set 10 w).set 11 x).set 12 y

def placed (s : State) (d : Nat) (tag w x y : PAddr) : State :=
  ⟨(loaded s w x y).regs,install s.mem (DirectMap.header d tag w x y)⟩

def called (s : State) (d : Nat) (pa va n tag w x y : PAddr) :=
  let t := (placed s d tag w x y).set 10 (Stack.addr d + 184)
  let t := ((t.set 11 va).set 12 pa).set 13 n
  (t.set 1 (PcRel.upper callPC Largest.entry)).set 1 returnPC

variable (h : Ready s d pa va n tag w x y)
include h

theorem writable : CanStore s.mem (DirectMap.header d tag w x y) :=
  StackStores.ready _ h.space (DirectMap.area h.room).ready

theorem reload : Early.run entry s load imageBank = some (savePC,loaded s w x y) := by
  apply Instruction.link (ops := rv_ops% load) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) h.first (by exact congrArg (· + 160) h.stack),
    PadIntegral.load (op := .ld) h.second (by exact congrArg (· + 168) h.stack),
    PadIntegral.load (op := .ld) h.third (by exact congrArg (· + 176) h.stack)]
  rfl

theorem write : Early.run savePC (loaded s w x y) save imageBank =
    some (setupPC,placed s d tag w x y) := by
  have slots := writable h
  unfold DirectMap.header at slots
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [Segment.save slots (by exact congrArg (· + 48) h.stack) (by exact h.flag),
    Segment.save slots.tail (by exact congrArg (· + 56) h.stack),
    Segment.save slots.tail.tail (by exact congrArg (· + 64) h.stack),
    Segment.save slots.tail.tail.tail (by exact congrArg (· + 72) h.stack)]
  rfl

theorem setup : Early.run setupPC (placed s d tag w x y) args imageBank =
    some (Largest.entry,called s d pa va n tag w x y) := by
  apply Instruction.link (ops := rv_ops% args) (by kernel_rfl)
  erw [Steps.addi (Stack.addr d + 184) (by exact congrArg (· + 184) h.stack),
    PadIntegral.move va (by exact h.base),PadIntegral.move pa (by exact h.start),
    PadIntegral.move n (by exact h.bytes),PadIntegral.core 1 (PcRel.upper callPC Largest.entry)]
  kernel_rfl

theorem execute : Early.run entry s sites imageBank = some (Largest.entry,called s d pa va n tag w x y) :=
  Early.run_chain (Early.run_chain (reload h) (write h)) (setup h)

theorem post : Post s (called s d pa va n tag w x y) d pa va n tag w x y := by
  obtain ⟨writes,init⟩ := DirectMap.putHeader (t := called s d pa va n tag w x y) h.room
    (writable h) (Writes.refl _ _ _)
  exact ⟨h.stack,fun ok => writes.has (h.space ok),rfl,rfl,rfl,rfl,rfl,rfl,rfl,init,writes⟩

end M0.Runtime.Kspace.Table.Boot.KernelMap.Args
