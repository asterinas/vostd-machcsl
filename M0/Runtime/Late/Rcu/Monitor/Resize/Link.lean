import M0.Runtime.Late.Rcu.Monitor.Resize.Proof

/-! Execute the inline path up to the actual SmallVec::resize entry. -/
namespace M0.Runtime.Late.Rcu.Monitor.Resize
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s : State} {sp x y : PAddr}

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}

theorem valid [BootWindow] (hc : KernelResume.Switch.Configured (GF := GF) c root)
    (a : Access cpu c K) (h : Ready s sp x y) :
    (contract (GF := GF) cpu s sp x y).Valid phys K cpu c := by
  unfold Binary.Contract.Valid
  dsimp only [contract,rows,List.cons_append,List.nil_append]
  have step := a.toAccess
  obtain ⟨u,v,w,_⟩ := effects s sp x y
  refine Probe.fetchStep hc step (Probe.placed lenPC) (mid := lowPC)
    (load64 (s := s) hc a lenPC lenOp 10 72 (cell sp 72) 0
      (h.slots _ (by decide)) h.len rfl (by decide) (congrArg (· + _) h.stack)) ?_
  refine Probe.fetchStep hc step (Probe.placed lowPC) (mid := highPC)
    (load64 (s := r0 s) hc a lowPC lowOp 11 80 (cell sp 80) x
      (h.slots _ (by decide)) h.low rfl (by decide) (congrArg (· + _) h.stack)) ?_
  refine Probe.fetchStep hc step (Probe.placed highPC) (mid := capPC)
    (load64 (s := r1 s x) hc a highPC highOp 12 88 (cell sp 88) y
      (h.slots _ (by decide)) h.high rfl (by decide) (congrArg (· + _) h.stack)) ?_
  refine Probe.fetchStep hc step (Probe.placed capPC) (mid := saveLenPC)
    (load64 (s := r2 s x y) hc a capPC capOp 13 96 (cell sp 96) 0
      (h.slots _ (by decide)) h.cap rfl (by decide) (congrArg (· + _) h.stack)) ?_
  refine Probe.fetchStep hc step (Probe.placed saveLenPC) (mid := saveLowPC)
    (store64 (s := r3 s x y) hc a saveLenPC saveLenOp 10 120 (cell sp 120)
      (h.slots _ (by decide)) rfl (congrArg (· + _) h.stack)) ?_
  refine Probe.fetchStep hc step (Probe.placed saveLowPC) (mid := saveHighPC)
    (store64 (s := w0 s sp x y) hc a saveLowPC saveLowOp 11 128 (cell sp 128)
      (afterWrite u (h.slots _ (by decide))) rfl (congrArg (· + _) h.stack)) ?_
  refine Probe.fetchStep hc step (Probe.placed saveHighPC) (mid := saveCapPC)
    (store64 (s := w1 s sp x y) hc a saveHighPC saveHighOp 12 136 (cell sp 136)
      (afterWrite v (afterWrite u (h.slots _ (by decide)))) rfl (congrArg (· + _) h.stack)) ?_
  refine Probe.fetchStep hc step (Probe.placed saveCapPC) (mid := addressPC)
    (store64 (s := w2 s sp x y) hc a saveCapPC saveCapOp 13 144 (cell sp 144)
      (afterWrite w (afterWrite v (afterWrite u (h.slots _ (by decide))))) rfl (congrArg (· + _) h.stack)) ?_
  refine Probe.fetchStep hc step (Probe.placed addressPC) (pointer h) ?_
  refine Probe.fetchStep hc step (Probe.placed argPC) (capacity s sp x y) ?_
  refine Probe.fetchStep hc step (Probe.placed zeroPC) (fill s sp x y) ?_
  exact invoke hc step (Probe.placed callPC) (Probe.placed (callPC+4)) (p := invokePair)
    ⟨rfl,rfl,rfl,rfl⟩ (show Call.target invokePair callPC = KA.monitorResize by decide +kernel)
    (fillArg s sp x y)

end M0.Runtime.Late.Rcu.Monitor.Resize
