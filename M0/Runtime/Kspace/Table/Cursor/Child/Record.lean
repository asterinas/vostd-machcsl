import M0.Runtime.Kspace.Table.Cursor.Child.Validate

/-! Construct the pending entry from the second PTE read. Only
SP + 64 through SP + 87 are overwritten by the three stores. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {bank : RamBank} {s t u v : State} {a lo hi source limit : PAddr}
    {d i : Nat} {x : BitVec 32} {stop : Bool}

open Pool.Transfer
open PadIntegral (Read)

def positions : Saves := [(12,64),(11,72),(18,80)]
def pending (d i : Nat) : Stores :=
  [(New.sp d + 64,New.sp d + 128),(New.sp d + 72,0),(New.sp d + 80,Enter.ord i)]

theorem area (layout : New.Layout d) : Slots.Area (d-240) 64 24 positions := by
  have := layout.room.aligned
  have := layout.room.upper
  have := layout.depth
  exact Slots.area _ _ _ _ (by omega) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

def recorded (s : State) (d i : Nat) : State :=
  ⟨(s.regs.set 10 0).set 12 (New.sp d + 128),install s.mem (pending d i)⟩

theorem recordRun (layout : New.Layout d) (space : Walk.StackSpace s.mem)
    (stack : s.regs.get 2 = New.sp d) (index : s.regs.get 18 = Enter.ord i)
    (pte : s.regs.get 11 = 0) :
    Early.run recordPC s record imageBank = some (allocPC,recorded s d i) := by
  have can : CanStore s.mem (pending d i) := StackStores.ready _ space (area layout).ready
  unfold pending at can
  apply Instruction.link (ops := rv_ops% record) (by kernel_rfl)
  erw [Caller.andi 0 (by change s.regs.get 11 &&& 1 = _; rw [pte]; decide +kernel),
    Steps.addi (New.sp d + 128) (by exact congrArg (· + 128) stack),
    Segment.save can (by exact congrArg (· + 64) stack),
    Segment.save can.tail (by exact congrArg (· + 72) stack) (by exact pte),
    Segment.save can.tail.tail (by exact congrArg (· + 80) stack) (by exact index),
    PadIntegral.branch (dest := rv_pc% KA.cursorNew [191]) false (by decide +kernel)
      (by rfl) (by kernel_rfl)]
  rfl

theorem footprint (layout : New.Layout d) (s : State) (i : Nat) :
    Writes s.mem (recorded s d i).mem (physical (New.sp d + 64)) 24 :=
  StackStores.footprint s.mem (pending d i) _ _ (area layout).bounds

structure Entry (m : Memory) (d i : Nat) : Prop where
  parent : Read imageBank m (New.sp d + 64) 8 (New.sp d + 128)
  value : Read imageBank m (New.sp d + 72) 8 0
  index : Read imageBank m (New.sp d + 80) 8 (Enter.ord i)

theorem recordedEntry (layout : New.Layout d) (space : Walk.StackSpace s.mem) (i : Nat) :
    Entry (recorded s d i).mem d i := by
  have ok : CanStore s.mem (pending d i) := StackStores.ready _ space (area layout).ready
  have sep : ((pending d i).map Prod.fst).Pairwise Borrow.disjoint := (area layout).apart
  exact ⟨StackStores.read ok sep 0 _ _,StackStores.read ok sep 1 _ _,StackStores.read ok sep 2 _ _⟩

end M0.Runtime.Kspace.Table.Cursor.Child
