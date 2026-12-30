import M0.Runtime.Kspace.Pool.Balance.Proof
import M0.Runtime.Early.Divide
import M0.Runtime.Metadata.Scan.Route

/-! The quotient uses the supervisor DIVU rule with the divisor
loaded from the published CPU count. No RAM size bound is needed. -/
namespace M0.Runtime.Kspace.Pool.Balance
open MachCSL M0.Early M0.Mapped Allocation Metadata Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {p : Inputs} {s : State} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem run (h : Ready s p) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (p.exitPC s) (t.own cpu) ∧ Post s t p := by
  have first := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (loadRun h)
  have div := Early.divuAt cpu hc access divPC 15 12 14 divide (s := loaded s p)
    (v := p.share) h.positive rfl
  obtain ⟨t,xs,sub,exec,post⟩ := finish h
  have tail : Route after testPC (divided s p) (p.exitPC s) t := ⟨xs,sub,exec⟩
  exact ⟨t,(first.append div).append (tail.path cpu hc bank access),post⟩

theorem valid (h : Ready s p) :
    (contract cpu s p).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Balance
