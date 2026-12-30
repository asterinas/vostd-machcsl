import M0.Runtime.Kspace.Pool.Acquire.Proof
import M0.Runtime.Atomic

/-! Compose the CSR and mapped atomic rules with the two ordinary
instruction windows. Keep the incoming translation token throughout. -/
namespace M0.Runtime.Kspace.Pool.Acquire
open MachCSL M0.Early M0.Mapped Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {base : PAddr}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem run (h : Ready s base) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t base := by
  have off : Binary.path phys K cpu cfg entry (s.own cpu) status preparePC
      ((s.set 10 0).own cpu) :=
    M0.Runtime.Atomic.statusBranchWith cpu hc access s entry 10 .BEQ 8
      status[0].2 status[1].2 status[2].2
  have setup := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (prepareRun h)
  have take := M0.Runtime.Atomic.lockValidWith cpu hc access (base + 8) amoPC amo 13 11 12
    (ok := h.supported)
  have locked := M0.Runtime.Atomic.Update.liftWith take (acquired h)
  have branch := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (testRun s base)
  exact ⟨_,((off.append setup).append locked).append branch,postOf h⟩

theorem valid (h : Ready s base) :
    (contract cpu s base).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Acquire
