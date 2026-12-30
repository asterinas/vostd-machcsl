import M0.Runtime.Kspace.Table.AllocEntry.EncodeChild.Spec
import M0.Runtime.Metadata.Borrow.Pack.Proof
import M0.Runtime.Metadata.Borrow.Encode.Link
import M0.Runtime.Metadata.Steps

/-! Construct the scalar tag and its aligned payload. The level is
passed to the callee in a1, and the descriptor returned by the lock
is saved in s2 for the eventual Option result. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.EncodeChild
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Claimed (dest)
open PadIntegral (move core)

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

variable {s : State} {a : PAddr} {d : Nat} {l : BitVec 8} {b : BootConfig}

def saved (s : State) (a : PAddr) := s.set 18 (Slot.va a 0)
def loaded (s : State) (a : PAddr) (l : BitVec 8) := (saved s a).set 11 (l.setWidth 64)
def packed (s : State) (a : PAddr) (d : Nat) (l : BitVec 8) : State :=
  let r := ((loaded s a l).regs.set 10 ((1 : PAddr) <<< 51)).set 10 a
  let r := (r.set 10 (dest d)).set 1 (PcRel.upper (rv_pc% KA.tableAllocEntry [71]) KA.pteFromRepr)
  ⟨r.set 1 reprReturn,put (physical (dest d+8)) 8 a (put (physical (dest d)) 2 1 s.mem)⟩

theorem saveRun (h : Input b s a d l) :
    Early.run lockReturn s save imageBank = some (childPC,saved s a) := by
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [move (Slot.va a 0) (by exact h.result)]
  rfl

theorem tagSpace (h : Input b s a d l) : Has s.mem (physical (dest d)) 2 :=
  Segment.narrow (h.space (Claimed.stackOK h.room).dst.2) (by decide)

theorem childSpace (h : Input b s a d l) :
    Has (put (physical (dest d)) 2 1 s.mem) (physical (dest d+8)) 8 :=
  (h.space (Claimed.stackOK h.room).ptr.2).put _ _ _

theorem packRun (h : Input b s a d l) :
    Early.run packPC (loaded s a l) pack imageBank =
      some (Update.fromReprPC,packed s a d l) := by
  have layout := Claimed.stackOK h.room
  have addr : s.regs.get 2 + 16 = dest d + 8 := by
    rw [h.stack,dest,BitVec.add_assoc]; rfl
  have tag : Store.sh.value (s.regs.get 9) = 1 := by rw [h.one]; rfl
  apply Instruction.link (ops := rv_ops% pack) (by kernel_rfl)
  erw [Segment.shl ((1 : PAddr) <<< 51) (by change s.regs.get 9 <<< (51 : Nat) = _; rw [h.one]),
    Segment.add a (by exact h.address),
    Segment.store (op := .sh) layout.half (tagSpace h) 1
      (by exact congrArg (· + 8) h.stack) (by exact tag),
    Segment.store (op := .sd) layout.ptr.1 (childSpace h) a (by exact addr) rfl,
    Steps.addi (dest d) (by exact congrArg (· + 8) h.stack),
    core 1 (PcRel.upper (rv_pc% KA.tableAllocEntry [71]) KA.pteFromRepr)]
  kernel_rfl

theorem stores (h : Input b s a d l) :
    Report.Word (packed s a d l).mem (physical (dest d)) 2 1 ∧
    Report.Word (packed s a d l).mem (physical (dest d+8)) 8 a ∧
    Writes s.mem (packed s a d l).mem (physical (dest d)) 16 :=
  Segment.pair (a := a) (tagSpace h) (childSpace h) (by decide) (Claimed.stackOK h.room).last

end M0.Runtime.Kspace.Table.AllocEntry.EncodeChild
