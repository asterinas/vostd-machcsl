import M0.Runtime.Kspace.Table.DirectMap.Forward.Advance.Proof
import M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Link

/-! Link the level test, ordinary increment and one-guard pop
using one set of instruction windows. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Advance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

variable {s t : State} {base sp start : PAddr} {l g : Page}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s base sp start l g) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) Boundary.rows (jumpPc (s.regs.get 1))
      (t.own cpu) ∧ Post s t base sp start l g := by
  by_cases edge : crosses l g start
  · obtain ⟨t,path,out⟩ := Boundary.runAt cpu hc image access (h.pop edge)
    exact ⟨_,path,by constructor; rw [ite_eq_left edge]; exact out⟩
  have stay (t : State) (out : Inside.Post s t base sp start l) : Post s t base sp start l g :=
    ⟨by rw [ite_eq_right edge]; exact out⟩
  by_cases same : l.tag = g.tag
  · have level := Page.tag_injective same
    subst g
    obtain ⟨t,path,out⟩ := runAt cpu hc image access h.toReadyAt
    exact ⟨t,Replay.Program.embedTransition path sameSites,stay t (atLevel out)⟩
  have setup : Inside.Ready s base sp start l g :=
    ⟨h.toReadyAt,lower h.within same,fun wrap => edge ⟨same,wrap⟩⟩
  obtain ⟨t,path,out⟩ := Inside.run cpu hc image access setup
  exact ⟨t,Replay.Program.embedTransition path innerSites,stay t out⟩

theorem valid (h : Ready s base sp start l g) :
    (contract (GF := GF) cpu s base sp start l g).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.Forward.Advance
