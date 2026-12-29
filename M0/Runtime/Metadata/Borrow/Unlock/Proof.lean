import M0.Runtime.Metadata.Borrow.Unlock.Spec
import M0.Runtime.Metadata.Borrow.Segment.Release
import M0.Runtime.Metadata.Borrow.Proof
import Batteries.Tactic.OpenPrivate

namespace M0.Runtime.Metadata.Borrow.Unlock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open PadIntegral (Read)
open Iris Iris.BI
open M0.Early.Instruction (execute)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

set_option maxRecDepth 65536
set_option maxHeartbeats 1100000

def tailOps (p : PAddr) : List Instruction :=
  [⟨p+12,p+16,.core (.simple (.auipc 1 (PcRel.hi20 (p+12) Guard.releasePC)))⟩,
   ⟨p+16,restoredPC,.core (.jalr 1 1 (PcRel.lo12 (p+12) Guard.releasePC))⟩]

def ops : List Instruction :=
  let p := Leaf.done
  ⟨p,p+2,.core (.simple (.addi 8 0 0))⟩ ::
  ⟨p+2,p+4,.load .ld 18 2 8⟩ ::
  (Segment.releaseOps (p+4) 18 8 ++ tailOps p)

theorem linked : sites.map Site.instruction = ops := by kernel_rfl

theorem run {s : State} {table : PAddr} (h : Ready s table) (whole : Whole (lock table) 4 s.mem) :
    ∃ t, Early.run Leaf.done s sites imageBank = some (Guard.releasePC,t) ∧ Post s t table := by
  obtain ⟨writable,zero⟩ := Allocation.release whole h.held
  refine ⟨⟨result s.regs table,put (lock table) 1 0 s.mem⟩,?_,
    rfl,rfl,zero,Writes.store ..,rfl,rfl,rfl,rfl⟩
  apply Instruction.link linked
  unfold ops
  erw [PadIntegral.literal 0,PadIntegral.load (op := .ld) (x := table) h.ptr]
  erw [Segment.unlockAt (r := (s.regs.set 8 0).set 18 table) (base := 18) (off := 8)
    (Leaf.done+4) h.access writable rfl (tailOps Leaf.done)]
  unfold tailOps
  erw [M0.Runtime.Metadata.Borrow.call Guard.releasePC,RegMap.set_set_same]
  rfl

end M0.Runtime.Metadata.Borrow.Unlock
