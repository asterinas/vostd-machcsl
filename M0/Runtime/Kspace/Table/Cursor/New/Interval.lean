import M0.Runtime.Kspace.Table.Cursor.New.Push
import M0.Runtime.Metadata.Unused.Check

/-! The chosen interval increases in the upper canonical half and
its two endpoints are page-aligned. No cursor error path is taken. -/
namespace M0.Runtime.Kspace.Table.Cursor.New
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Pool.Transfer
open PadIntegral (Read)
open PadIntegral (core move literal branch)

variable {s t u : State} {root limit : PAddr} {d : Nat} {m n : Memory}

open private M0.Runtime.Metadata.Unused.shift from M0.Runtime.Metadata.Unused.Check

theorem inside (range : Range limit) : (direct limit ||| direct 0) <<< 52 = 0 := by
  have last : (direct limit).toNat % 4096 = 0 := by
    rw [range.endAt]
    have := range.aligned
    omega
  have first : (direct 0).toNat % 4096 = 0 := by decide +kernel
  rw [BitVec.shiftLeft_or_distrib,M0.Runtime.Metadata.Unused.shift last,M0.Runtime.Metadata.Unused.shift first]
  rfl

def bounded (s : State) (limit : PAddr) :=
  let r := (s.regs.set 19 (direct 0)).set 14 (direct limit)
  let r := ((r.set 12 (-1)).set 12 (direct 0)).set 13 (direct 0 + (-1))
  State.mk (((r.set 12 1).set 13 1).set 12 1) s.mem

def checked (s : State) (limit : PAddr) :=
  ((bounded s limit).set 12 (direct limit ||| direct 0)).set 12 0

theorem intervalRun (h : Ready s root limit d) :
    Early.run intervalPC (tested s limit d) interval imageBank =
      some (alignPC,bounded (tested s limit d) limit) := by
  have writes := testedEdits h
  have first := h.room.slot 32
  have last := h.room.slot 40
  have before := h.layout.base
  have start : Read imageBank (tested s limit d).mem (Stack.addr d + 32) 8 (direct 0) :=
    ⟨first.1.1,writes.keep h.first (.inl (Nat.le_trans (Nat.le_of_eq before)
      (Nat.le_trans (by omega) (Nat.le_of_eq first.2.symm))))⟩
  have stop : Read imageBank (tested s limit d).mem (Stack.addr d + 40) 8 (direct limit) :=
    ⟨last.1.1,writes.keep h.last (.inl (Nat.le_trans (Nat.le_of_eq before)
      (Nat.le_trans (by omega) (Nat.le_of_eq last.2.symm))))⟩
  have addr : s.regs.get 14 + 8 = Stack.addr d + 40 := by
    rw [h.interval,BitVec.add_assoc]
    rfl
  have shift : (-1 : PAddr) <<< 47 = direct 0 := by decide +kernel
  have below : (direct 0 + (-1)).ult (direct 0) = true := by decide +kernel
  apply Instruction.link (ops := rv_ops% interval) (by kernel_rfl)
  erw [Segment.deref start (by exact h.interval),
    PadIntegral.load (op := .ld) (x := direct limit) stop (by exact addr),
    literal (-1),Segment.shl (direct 0) (by exact shift),Steps.addi (direct 0 + (-1)),
    Steps.alu 1 (by
      change (if (direct 0).ult (direct limit) then (1 : PAddr) else 0) = 1
      rw [h.range.forward]; rfl),
    Steps.alu 1 (by
      change (if (direct 0 + (-1)).ult (direct 0) then (1 : PAddr) else 0) = 1
      rw [below]; rfl),Segment.mask 1 (by exact (by decide +kernel : (1:PAddr) &&& 1 = 1)),
    branch (dest := rv_pc% KA.cursorNew [36]) false (by decide +kernel) (by rfl)
      (by kernel_rfl)]
  rfl

theorem alignRun (s : State) (range : Range limit) :
    Early.run alignPC (bounded s limit) align imageBank = some (handlePC,checked s limit) := by
  apply Instruction.link (ops := rv_ops% align) (by kernel_rfl)
  erw [core 12 (direct limit ||| direct 0)
    (by simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),Segment.shl 0 (by exact inside range),
    branch (dest := handlePC) true (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem checksRun (h : Ready s root limit d) :
    Early.run entry s checks imageBank =
      some (handlePC,checked (tested s limit d) limit) :=
  Early.run_chain (Early.run_chain (Early.run_chain (pushRun h) (spillRun h)) (testRun h))
    (Early.run_chain (intervalRun h) (alignRun _ h.range))

end M0.Runtime.Kspace.Table.Cursor.New
