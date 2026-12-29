import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Commit.Release
import M0.Runtime.Metadata.Borrow.Proof
import Batteries.Tactic.OpenPrivate

/-! The three sites have different PC-relative calls to the same memset.
The failure site loads the source location for Option::unwrap_failed. -/
namespace M0.Runtime.Metadata.Borrow.Commit
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Pools
open Reserve (Level)
open Choose (Lane pool pick commitPC failurePC)
open M0.Early.Instruction (execute)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

set_option maxRecDepth 65536
set_option maxHeartbeats 1100000

def clearOps (l : Level) : List Instruction :=
  let p := commitPC l + 12 + 8
  [⟨p,p+4,.core (.simple (.add 8 27 23))⟩,
   ⟨p+4,p+6,.core (.simple (.lui 12 1))⟩,
   ⟨p+6,p+8,.core (.simple (.add 10 0 8))⟩,
   ⟨p+8,p+10,.core (.simple (.addi 11 0 0))⟩,
   ⟨p+10,p+14,.core (.simple (.auipc 1 (PcRel.hi20 (p+10) memsetPC)))⟩,
   ⟨p+14,returnPC l,.core (.jalr 1 1 (PcRel.lo12 (p+10) memsetPC))⟩]

def failOps : List Instruction :=
  let p := rv_next% failurePC [2]
  [⟨p,p+4,.core (.simple (.auipc 10 (PcRel.hi20 p location)))⟩,
   ⟨p+4,p+8,.core (.simple (.addi 10 10 (PcRel.lo12 p location)))⟩,
   ⟨p+8,p+12,.core (.simple (.auipc 1 (PcRel.hi20 (p+8) panicPC)))⟩,
   ⟨p+12,unreachablePC,.core (.jalr 1 1 (PcRel.lo12 (p+8) panicPC))⟩]

theorem successDecoded (l : Level) : (success l).map Site.instruction =
    updateOps (commitPC l) ++ (releaseOps (commitPC l+12) ++ clearOps l) := by
  cases l <;> kernel_rfl

theorem failureDecoded : failure.map Site.instruction = releaseOps failurePC ++ failOps :=
  by kernel_rfl

def clearing (l : Level) (r : RegMap) (a : PAddr) :=
  let u := ((updated r a).set 8 (direct a)).set 12 4096
  ((u.set 10 (direct a)).set 11 0).set 1 (returnPC l)

def failed (r : RegMap) := (r.set 10 location).set 1 unreachablePC

variable {s : State} {k : Lane} {c : Cursors}

theorem callMemset (l : Level) (h : Ready s c) (ok : pick c = some k) :
    Early.run (commitPC l) s (success l) imageBank =
      some (memsetPC,⟨clearing l s.regs (pool c k).tail,changePool s.mem c⟩) := by
  let a := (pool c k).tail
  have lock : (updated s.regs a).get 21 = KA.allocator := h.allocator
  have target : (updated s.regs a).get 27 + (updated s.regs a).get 23 = direct a := by
    change a + s.regs.get 23 = _
    rw [h.linear,BitVec.add_comm]
    rfl
  apply Instruction.link (successDecoded l)
  erw [update _ h ok,unlock _ lock (afterUpdate h k).1]
  unfold clearOps
  erw [Segment.add (direct a) target,PadIntegral.core 12 4096,PadIntegral.move (direct a),
    PadIntegral.literal 0,M0.Runtime.Metadata.Borrow.call memsetPC
      (by cases l <;> decide +kernel),RegMap.set_set_same]
  rw [changePool,ok]
  rfl

theorem callPanic (h : Ready s c) (miss : pick c = none) :
    Early.run failurePC s failure imageBank =
      some (panicPC,⟨failed s.regs,changePool s.mem c⟩) := by
  apply Instruction.link failureDecoded
  erw [unlock _ h.allocator (release h.whole h.held).1]
  unfold failOps
  erw [PadIntegral.core 10 (PcRel.upper (rv_next% failurePC [2]) location),PadIntegral.core 10 location,
    M0.Runtime.Metadata.Borrow.call panicPC]
  simp only [Instruction.execute,RegMap.set_set_same,changePool,miss]
  rfl

end M0.Runtime.Metadata.Borrow.Commit
