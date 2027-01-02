import M0.Runtime.Late.Rcu.Proof

/-! Link the frame setup to the next LR instruction. -/
namespace M0.Runtime.Late.Rcu
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}
    {s : State} {sp : PAddr}

theorem valid (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K) (h : Ready s sp) :
    (contract (GF := GF) cpu s sp).Valid phys K cpu c := by
  unfold Binary.Contract.Valid
  dsimp only [contract,rows]
  have step := a.toAccess
  refine Probe.fetchStep hc step (Probe.placed KA.rcuSlow) (pushFrame h) ?_
  refine Probe.fetchStep hc step (Probe.placed savePC) (mid := secondPC)
    (store64 (s := pushed s sp) hc a savePC link 1 136 (raSlot sp) h.first rfl rfl) ?_
  refine Probe.fetchStep hc step (Probe.placed secondPC) (mid := movePC)
    (store64 (s := saved s sp) hc a secondPC spill 8 128 (s0Slot sp) h.afterFirst rfl rfl) ?_
  refine Probe.fetchStep hc step (Probe.placed movePC) (keepObject s sp) ?_
  refine Probe.fetchStep hc step (Probe.placed maskPC) (setMask s sp) ?_
  refine Probe.fetchStep hc step (Probe.placed fieldPC) (addressFlag s sp) ?_
  exact Probe.fetchStep hc step (Probe.placed onePC) (setOne s sp) (Binary.done cpu c _ _)

end M0.Runtime.Late.Rcu
