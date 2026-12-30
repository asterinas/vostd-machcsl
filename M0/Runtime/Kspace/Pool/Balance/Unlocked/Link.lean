import M0.Runtime.Kspace.Pool.Balance.Unlocked.Proof
import M0.Runtime.Kspace.Pool.Balance.Unlocked.Amount
import M0.Runtime.Early.Divide
import M0.Runtime.Metadata.Scan.Route

/-! Recover the return address and skip release of an unheld lock. -/
namespace M0.Runtime.Kspace.Pool.Balance.Unlocked
open MachCSL M0.Early M0.Mapped Allocation Metadata Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    {p : Inputs} {s : State} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem run (h : Ready s p) (stay : p.move = none) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (jumpPc (s.regs.get 1)) (t.own cpu) ∧
      Post s t p := by
  have first := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (loadRun h)
  have div := Early.divuAt cpu hc access divPC 15 12 14 divide (s := loaded s p)
    (v := p.share) h.positive rfl
  obtain ⟨t,xs,sub,exec,post⟩ := finish h stay
  have tail : Route afterSites testPC (divided s p) (jumpPc (s.regs.get 1)) t := ⟨xs,sub,exec⟩
  exact ⟨t,(first.append div).append (tail.path cpu hc bank access),post⟩

theorem through (h : Caller s p) (stay : p.move = none) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) returnRows Return.entry (t.own cpu) ∧
      Post s t p := by
  obtain ⟨u,first,post⟩ := run cpu hc bank access h.toReady stay
  have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (bypassRun h post)
  rw [h.ra,show jumpPc BalanceCall.returnPC = Release.entry by kernel_rfl] at first
  exact ⟨_,first.append last,skipped post stay⟩

theorem valid (h : Caller s p) (stay : p.move = none) :
    (contract cpu s p).Valid phys K cpu cfg := by
  obtain ⟨t,path,post⟩ := through cpu hc bank access h stay
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact post

end M0.Runtime.Kspace.Pool.Balance.Unlocked
