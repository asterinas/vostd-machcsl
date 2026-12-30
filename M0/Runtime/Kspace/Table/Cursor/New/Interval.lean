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

variable {source rank lo hi : PAddr}

theorem inside (first : lo.toNat % 4096 = 0) (last : hi.toNat % 4096 = 0) :
    (hi ||| lo) <<< 52 = 0 := by
  rw [BitVec.shiftLeft_or_distrib,M0.Runtime.Metadata.Unused.shift last,M0.Runtime.Metadata.Unused.shift first]
  rfl

def bounded (s : State) (lo hi : PAddr) :=
  let r := (s.regs.set 19 lo).set 14 hi
  let r := ((r.set 12 (-1)).set 12 (direct 0)).set 13 (direct 0 + (-1))
  State.mk (((r.set 12 1).set 13 1).set 12 1) s.mem

def checked (s : State) (lo hi : PAddr) :=
  ((bounded s lo hi).set 12 (hi ||| lo)).set 12 0

theorem intervalRun (h : CheckArgs s d source rank lo hi) :
    Early.run intervalPC (testing s d source rank) interval imageBank =
      some (alignPC,bounded (testing s d source rank) lo hi) := by
  have writes := testingEdits h
  have first := h.layout.room.slot 32
  have last := h.layout.room.slot 40
  have before := h.layout.base
  have start : Read imageBank (testing s d source rank).mem (Stack.addr d + 32) 8 lo :=
    ⟨first.1.1,writes.keep h.first (.inl (Nat.le_trans (Nat.le_of_eq before)
      (Nat.le_trans (by omega) (Nat.le_of_eq first.2.symm))))⟩
  have stop : Read imageBank (testing s d source rank).mem (Stack.addr d + 40) 8 hi :=
    ⟨last.1.1,writes.keep h.last (.inl (Nat.le_trans (Nat.le_of_eq before)
      (Nat.le_trans (by omega) (Nat.le_of_eq last.2.symm))))⟩
  have addr : s.regs.get 14 + 8 = Stack.addr d + 40 := by
    rw [h.interval,BitVec.add_assoc]
    rfl
  have shift : (-1 : PAddr) <<< 47 = direct 0 := by decide +kernel
  apply Instruction.link (ops := rv_ops% interval) (by kernel_rfl)
  erw [Segment.deref start (by exact h.interval),
    PadIntegral.load (op := .ld) (x := hi) stop (by exact addr),
    literal (-1),Segment.shl (direct 0) (by exact shift),Steps.addi (direct 0 + (-1)),
    Steps.alu 1 (by
      change (if lo.ult hi then (1 : PAddr) else 0) = 1
      rw [h.forward]; rfl),
    Steps.alu 1 (by
      change (if (direct 0 + (-1)).ult lo then (1 : PAddr) else 0) = 1
      rw [h.upper]; rfl),Segment.mask 1 (by exact (by decide +kernel : (1:PAddr) &&& 1 = 1)),
    branch (dest := rv_pc% KA.cursorNew [36]) false (by decide +kernel) (by rfl)
      (by kernel_rfl)]
  rfl

theorem alignRun (s : State) (first : lo.toNat % 4096 = 0) (last : hi.toNat % 4096 = 0) :
    Early.run alignPC (bounded s lo hi) align imageBank = some (handlePC,checked s lo hi) := by
  apply Instruction.link (ops := rv_ops% align) (by kernel_rfl)
  erw [core 12 (hi ||| lo)
    (by simp only [Action.compute,checkedWrite,applyWord_eq]; rfl),Segment.shl 0 (by exact inside first last),
    branch (dest := handlePC) true (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem validate (h : CheckArgs s d source rank lo hi) :
    Early.run entry s checks imageBank =
      some (handlePC,checked (testing s d source rank) lo hi) :=
  Early.run_chain (Early.run_chain (Early.run_chain (pushRun h) (spillRun h)) (testRun h))
    (Early.run_chain (intervalRun h) (alignRun _ h.aligned.1 h.aligned.2))

end M0.Runtime.Kspace.Table.Cursor.New
