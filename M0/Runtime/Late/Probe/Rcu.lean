import M0.Runtime.Late.Probe.Code
import M0.Runtime.Late.Pair
import M0.Runtime.Metadata.Borrow.Segment.Subword

/-! Follow the RCU initialization slow edge up to try_call_once_slow.
JALR writes the address of the jump back to the second probe. -/
namespace M0.Runtime.Late.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1100000
set_option maxRecDepth 65536

open Metadata.Borrow

def address : AddressPair.Pair :=
  ⟨rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [135]],
   rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [136]]⟩

def invokePC := rv_pc% KA.ostdInit [137]
def returnPC := rv_pc% KA.ostdInit [139]

def call : Call.Pair :=
  ⟨rv_row% KA.lateSnapshot [invokePC],
   rv_row% KA.lateSnapshot [rv_pc% KA.ostdInit [138]]⟩

def slowRows := AddressPair.rows address rcu.slow ++ Call.rows call invokePC
def rcuRows := rcu.rows ++ slowRows

def slowState (s : State) := (s.set 10 KA.rcuMonitor).set 1 returnPC
def entered (s : State) (v : BitVec 8) := slowState (rcu.result s v)

theorem arguments (s : State) (v : BitVec 8) :
    (entered s v).regs.get 10 = KA.rcuMonitor ∧ (entered s v).regs.get 1 = returnPC ∧
    (entered s v).regs.get 8 = 2 ∧ (entered s v).mem = s.mem := ⟨rfl,rfl,rfl,rfl⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}
    (hc : KernelResume.Switch.Configured (GF := GF) c root) (a : Access cpu c K)
    {s : State} {v : BitVec 8}

include hc a

theorem slow (s : State) :
    Binary.path phys K cpu c rcu.slow (s.own cpu) slowRows KA.rcuSlow ((slowState s).own cpu) := by
  have addr := materialize hc a (placed rcu.slow) (placed (rcu.slow+4)) (p := address)
    (d := 10) ⟨rfl,rfl,rfl,rfl,by decide⟩
    (show AddressPair.target address rcu.slow = KA.rcuMonitor by decide +kernel) s
  have go := invoke hc a (placed invokePC) (placed (invokePC+4)) (p := call)
    ⟨rfl,rfl,rfl,rfl⟩
    (show Call.target call invokePC = KA.rcuSlow by decide +kernel) (s.set 10 KA.rcuMonitor)
  rw [show rcu.slow + 8 = invokePC by rfl] at addr
  rw [show invokePC + 8 = returnPC by rfl] at go
  exact addr.append go

theorem enter (flag : Report.Word s.mem (phys rcu.flag) 1 v) (cold : v ≠ 2) :
    Binary.path phys K cpu c KernelResume.backPC (s.own cpu) rcuRows KA.rcuSlow
      ((entered s v).own cpu) := by
  have ready : Ready rcu s v := ⟨flag,fun eq => by cases eq⟩
  have probe := valid hc a rcuLinked ready
  simp only [Binary.Contract.Valid,contract,Site.exitPC,ite_eq_right cold] at probe
  exact probe.append (slow hc a _)

theorem enterZero {w : BitVec 32} (flag : Report.Word s.mem (phys rcu.flag) 4 w)
    (cold : nthByte (n := 4) w 0 = 0) :
    Binary.path phys K cpu c KernelResume.backPC (s.own cpu) rcuRows KA.rcuSlow
      ((entered s 0).own cpu) := by
  intro elf ok
  unfold State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨Hr,Hm⟩,HΦ⟩
  ihave %byte := Segment.subword (GF := GF) (p := phys rcu.flag) (i := 0)
    flag rfl (by decide) $$ Hm
  rw [cold] at byte
  have path := enter hc a (v := 0) byte (by decide) elf ok
  unfold State.own at path
  iapply path
  iframe Hw Hc Hclk Hp HT Hr Hm HΦ

end M0.Runtime.Late.Probe
