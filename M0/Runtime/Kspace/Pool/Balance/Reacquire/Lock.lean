import M0.Runtime.Kspace.Pool.Balance.Reacquire.Spec
import M0.Runtime.AtomicAmo
import M0.Runtime.Atomic

/-! With SIE clear, the masked status value is zero on both paths.
The successful AMO sets the lock word and returns the old zero. -/
namespace M0.Runtime.Kspace.Pool.Balance.Reacquire
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (literal core)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

def statusReg (d : Bool) : BitVec 5 := if d then 14 else 13
def ptrReg (d : Bool) : BitVec 5 := if d then 15 else 14
def oneReg (d : Bool) : BitVec 5 := if d then 13 else 15

def setupState (s : State) (d : Bool) :=
  ((s.set (statusReg d) 0).set (ptrReg d) KA.globalPool).set (oneReg d) 1

def lockedState (s : State) (d : Bool) : State :=
  ⟨(setupState s d).regs.set 16 0,put buddyLockPA 4 1 s.mem⟩

def checked (s : State) (d : Bool) := (lockedState s d).set 16 0

def lockRows (d : Bool) := status d ++ code (setup d) ++ [(amoPC d,amo d)] ++ code (test d)

theorem setupRun (s : State) (d : Bool) :
    Early.run (setupPC d) (s.set (statusReg d) 0) (setup d) imageBank =
      some (amoPC d,setupState s d) := by
  cases d
  · apply Instruction.link (ops := rv_ops% (setup false)) (by kernel_rfl)
    erw [core 14 (PcRel.upper (setupPC false) KA.globalPool),Steps.addi KA.globalPool (by kernel_rfl),
      literal 1,RegMap.set_set_same]
    rfl
  · apply Instruction.link (ops := rv_ops% (setup true)) (by kernel_rfl)
    erw [core 15 (PcRel.upper (setupPC true) KA.globalPool),Steps.addi KA.globalPool (by kernel_rfl),
      literal 1,RegMap.set_set_same]
    rfl

theorem acquire {s : State} (d : Bool) (free : Word s.mem buddyLockPA 4 0) :
    (Atomic.lockUpdate KA.globalPool (amoPC d) (amo d) 16 (ptrReg d) (oneReg d)).run
      (setupState s d) = some (testPC d,lockedState s d) := by
  have yes : (Atomic.lockUpdate KA.globalPool (amoPC d) (amo d) 16 (ptrReg d) (oneReg d)).accept
      (setupState s d).regs = true := by cases d <;> kernel_rfl
  unfold Atomic.Update.run
  rw [ite_eq_left yes]
  change (access buddyLockPA 4 (some 1) s.mem).bind _ = _
  rw [write_ok free]
  cases d <;> kernel_rfl

theorem testRun (s : State) (d : Bool) :
    Early.run (testPC d) (lockedState s d) (test d) imageBank =
      some (storePC d,checked s d) := by cases d <;> kernel_rfl

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {s : State} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem lock (d : Bool) (free : Word s.mem buddyLockPA 4 0) :
    Binary.path phys K cpu cfg (acquirePC d) (s.own cpu) (lockRows d) (storePC d)
      ((checked s d).own cpu) := by
  have off : Binary.path phys K cpu cfg (acquirePC d) (s.own cpu) (status d) (setupPC d)
      ((s.set (statusReg d) 0).own cpu) := by
    cases d
    · exact M0.Runtime.Atomic.statusBranchWith cpu hc access s (acquirePC false) 13 .BEQ 8
        (status false)[0].2 (status false)[1].2 (status false)[2].2
    · exact M0.Runtime.Atomic.statusBranchWith cpu hc access s (acquirePC true) 14 .BEQ 8
        (status true)[0].2 (status true)[1].2 (status true)[2].2
  have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (setupRun s d)
  have take := M0.Runtime.Atomic.lockValidWith cpu hc access KA.globalPool (amoPC d) (amo d)
    16 (ptrReg d) (oneReg d) (by cases d <;> rfl) (by cases d <;> decide +kernel)
  have held := M0.Runtime.Atomic.Update.liftWith take (acquire (s := s) d free)
  have branch := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (testRun s d)
  exact ((off.append start).append held).append branch

end M0.Runtime.Kspace.Pool.Balance.Reacquire
