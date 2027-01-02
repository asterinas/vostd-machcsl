import M0.Runtime.AtomicAccess
import M0.Runtime.Late.Rcu.Claim.Store

/-! Frame the compare-exchange with the remainder of the caller's memory. -/
namespace M0.Runtime.Late.Rcu.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

variable {s : State} {va : PAddr} {v : BitVec 32}

def written (v : BitVec 32) := (candidate v).extractLsb' 0 32

private theorem truncateSign {n : Nat} (hn : n ≤ 32) (v : BitVec 32) :
    (v.signExtend 64).extractLsb' 0 n = v.extractLsb' 0 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',Nat.zero_add,BitVec.getLsbD_signExtend,
    show i < 64 by omega,show i < 32 by omega,ite_true,decide_true,Bool.true_and]

theorem lowZero (cold : nthByte (n := 4) v 0 = 0) : low v = 0 := by
  change (v.signExtend 64 &&& (BitVec.allOnes 8).setWidth 64) = 0
  rw [BitVec.and_setWidth_allOnes 56 8,BitVec.setWidth_eq_extractLsb' (by decide),
    truncateSign (by decide)]
  change 0#56 ++ nthByte (n := 4) v 0 = 0
  rw [cold]
  rfl

theorem writtenEq (cold : nthByte (n := 4) v 0 = 0) : written v = 1 ^^^ v := by
  rw [written,candidate_of_zero (lowZero cold),BitVec.extractLsb'_xor,
    truncateSign (by decide)]
  have eq : v.extractLsb' 0 32 = v := by ext i hi; simp
  rw [eq]
  rfl

def claimed (s : State) (va : PAddr) (v : BitVec 32) : State :=
  ⟨(s.regs.set 13 (v.signExtend 64)).set 14 0,put (phys va) 4 (written v) s.mem⟩

theorem changedOnly (h : Ready s va v) :
    Report.Word (claimed s va v).mem (phys va) 4 (written v) ∧
    Writes s.mem (claimed s va v).mem (phys va) 4 :=
  ⟨Allocation.same ⟨v,h.word⟩ (written v),Writes.store _ _ _ (written v)⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}

def claim (cpu : CPU) (s : State) (va : PAddr) (v : BitVec 32) : Binary.Contract GF where
  entry := lrPC
  exitPC := exitPC
  code := code
  pre := s.own cpu
  post := (claimed s va v).own cpu

theorem claimValid [BootWindow] (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K) (h : Ready s va v) (cold : low v = 0) :
    (claim (GF := GF) cpu s va v).Valid phys K cpu c := by
  have l : Location va := ⟨h.data,h.aligned,h.offset,h.ram⟩
  have op : Operands s.regs va := ⟨h.addr,h.mask,h.one⟩
  exact Atomic.Update.liftWord (s := s) (r := (claimed s va v).regs)
    (write_ok h.word (written v)) (update hc a l op cold)

end M0.Runtime.Late.Rcu.Claim
