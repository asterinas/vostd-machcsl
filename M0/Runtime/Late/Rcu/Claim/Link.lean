import M0.Runtime.Late.Rcu.Claim.Proof

/-! The success path prepares the SC operand. The other path skips the store. -/
namespace M0.Runtime.Late.Rcu.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1600000
set_option maxRecDepth 65536


private theorem andDistrib (x y z : PAddr) :
    ((x ^^^ y) &&& z) = (x &&& z) ^^^ (y &&& z) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor]
  cases z.getLsbD i <;> simp

theorem candidate_of_zero (cold : low v = 0) :
    candidate v = 1 ^^^ v.signExtend 64 := by
  unfold low at cold
  rw [candidate,andDistrib,cold]
  rfl

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}
    {s : State} {va : PAddr} {v : BitVec 32}
variable [BootWindow] (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Probe.Access cpu c K)

include hc a

theorem valid (h : Ready s va v) :
    (contract (GF := GF) cpu s v).Valid phys K cpu c := by
  unfold Binary.Contract.Valid
  dsimp only [contract,probe]
  refine Probe.fetchStep hc a (Probe.placed lrPC) (reserve hc a h) ?_
  refine Probe.fetchStep hc a (Probe.placed extractPC) (getStatus h) ?_
  exact Probe.fetchStep hc a (Probe.placed testPC) (branch s v) (Binary.done cpu c _ _)

theorem toSC (h : Ready s va v) (cold : low v = 0) :
    Binary.path phys K cpu c lrPC (s.own cpu) rows scPC ((preparedWord s v).own cpu) := by
  have head := valid hc a h
  simp only [Binary.Contract.Valid,contract,destination,ite_eq_left cold] at head
  refine head.append ?_
  unfold prepare
  refine Probe.fetchStep hc a (Probe.placed deltaPC) (difference h) ?_
  refine Probe.fetchStep hc a (Probe.placed selectPC) (limitBits h) ?_
  exact Probe.fetchStep hc a (Probe.placed mergePC) (combine s v) (Binary.done cpu c _ _)

end M0.Runtime.Late.Rcu.Claim
