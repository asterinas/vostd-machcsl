import M0.Runtime.Kspace.Table.Cursor.Child.Advance.Spec

/-! Recover the physical address of the allocated table from the
returned descriptor. The shifted address is computed across a fence. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child.Advance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2700000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a child word old limit source lo hi : PAddr}
    {d i : Nat} {l : BitVec 8} {rank : PAddr}

open PadIntegral (branch literal move)
open Pool.Transfer.Caller (andi)

def accepted (s : State) (a : PAddr) := ((s.set 10 1).set 22 (Slot.va a 0)).set 10 1
def shifted (s : State) (child : PAddr) :=
  (s.set 12 (Slot.va child 0 >>> 6)).set 12 (Pool.Finish.Drop.offset child)
def advanced (s : State) (rank child : PAddr) :=
  let q := (s.set 13 rank).set 9 New.descriptorBias
  (q.set 9 child).set 22 (Slot.va child 0)

theorem successRun (h : Ready b s a child rank d) :
    Early.run afterPC s success imageBank = some (offsetPC,accepted s a) := by
  apply Instruction.link (ops := rv_ops% success) (by kernel_rfl)
  erw [andi 1 (by change s.regs.get 10 &&& 1 = 1; rw [h.tag]; rfl),
    branch (dest := rv_pc% KA.cursorNew [302]) false (by decide +kernel) (by rfl) (by kernel_rfl),
    PadIntegral.load (op := .ld) (x := Slot.va a 0) h.saved
      (by exact congrArg (· + 128) h.stack),literal 1,Steps.jump offsetPC]
  rfl

theorem releaseFence {r : RegMap} {m : Memory} {pc npc : PAddr} {ops : List Instruction} :
    Instruction.execute imageBank pc ⟨r,m⟩ (⟨pc,npc,.core (.fence 0 3 1 0 0)⟩::ops) =
      Instruction.execute imageBank npc ⟨r,m⟩ ops := by
  rw [Instruction.execute,ite_eq_left rfl]
  rfl

theorem offsetRun (h : s.regs.get 11 = Slot.va child 0) :
    Early.run offsetPC s offset imageBank = some (unlockPC,shifted s child) := by
  have eq : (Slot.va child 0 >>> 6) <<< 12 = Pool.Finish.Drop.offset child := by
    rw [show Slot.va child 0 = Unused.cursor child from BitVec.add_zero _]
    rfl
  apply Instruction.link (ops := rv_ops% offset) (by kernel_rfl)
  erw [Segment.shr (Slot.va child 0 >>> 6) (by change s.regs.get 11 >>> 6 = _; rw [h]),
    releaseFence,Segment.shl (Pool.Finish.Drop.offset child) (by exact eq)]
  rfl

theorem loopRun (stack : s.regs.get 2 = New.sp d) (current : s.regs.get 20 = rank)
    (low : rank = 1 ∨ rank = 2) (value : s.regs.get 11 = Slot.va child 0)
    (bias : PadIntegral.Read imageBank s.mem (New.sp d + 24) 8 New.descriptorBias)
    (off : s.regs.get 12 = Pool.Finish.Drop.offset child) (align : child.toNat % 4096 = 0) :
    Early.run loopPC s loop imageBank = some (Find.entry,advanced s rank child) := by
  have restored : New.descriptorBias + s.regs.get 12 = child := by
    rw [off,BitVec.add_comm]
    exact Pool.Finish.Drop.physicalAddress align
  have mask : s.regs.get 20 &&& 255 = rank := by
    rw [current]
    rcases low with rfl|rfl <;> rfl
  have nz : bcond .BNE rank 0 = true := by rcases low with rfl|rfl <;> rfl
  apply Instruction.link (ops := rv_ops% loop) (by kernel_rfl)
  erw [andi rank (by exact mask),
    PadIntegral.load (op := .ld) (x := New.descriptorBias) bias
      (by exact congrArg (· + 24) stack),
    Segment.add child (by exact restored),move (Slot.va child 0) (by exact value),
    branch (dest := Find.entry) true (by decide +kernel) (by exact nz) (by kernel_rfl)]
  rfl

end M0.Runtime.Kspace.Table.Cursor.Child.Advance
