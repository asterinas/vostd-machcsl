import M0.Runtime.Late.Rcu.Monitor.Resize.Body.Proof

/-! Reach the extend branch for a fresh vector. The caller supplies the
new frame and the current capacity word separately from instruction fetch. -/
namespace M0.Runtime.Late.Rcu.Monitor.Resize.Body
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}
    {s : State} {sp ptr : PAddr}

theorem valid (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K) (h : Ready s sp ptr) :
    (contract (GF := GF) cpu s sp ptr).Valid phys K cpu c := by
  unfold Binary.Contract.Valid
  dsimp only [contract,rows]
  have step := a.toAccess
  refine Probe.fetchStep hc step (Probe.placed pushPC) (pushFrame s sp h.stack) ?_
  refine Spill.prepend hc a linked (s := pushed s sp) (sp := frame sp) (tail := tailRows)
    rfl h.slots ?_
  unfold tailRows
  refine Probe.fetchStep hc step (Probe.placed readPC) (load hc a h) ?_
  refine Probe.fetchStep hc step (Probe.placed twoPC) (two s sp) ?_
  refine Probe.fetchStep hc step (Probe.placed testPC) (inlineTest s sp) ?_
  refine Probe.fetchStep hc step (Probe.placed movePC) (move s sp) ?_
  refine Probe.fetchStep hc step (Probe.placed addressPC) (address h) ?_
  exact Probe.fetchStep hc step (Probe.placed comparePC) (positive h) (Binary.done cpu c _ _)

end M0.Runtime.Late.Rcu.Monitor.Resize.Body
