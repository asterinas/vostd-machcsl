import M0.Runtime.Metadata.Mark.Start.Proof
import M0.Runtime.Metadata.Mark.Source
import M0.Runtime.Metadata.Scan.Route

namespace M0.Runtime.Metadata.Mark.Start
open MachCSL M0.Early M0.Mapped Allocation Borrow
open Iris M0.Regions.Normalize

variable {s : State} {rs : List Region}

theorem ready {b : BootConfig} (src : Source b s) :
    Ready (layoutFor b).regions s :=
  ⟨src.base,(by intro he; cases he),src.table⟩

theorem route (high : Bool) (h : Ready rs s) :
    ∃ t, Route allSites (entry high) s loopPC t ∧ Post s t rs.length := by
  obtain ⟨t,steps,post⟩ := run high h
  refine ⟨t,⟨sites high,?_,steps⟩,post⟩
  intro i hit
  simp only [allSites,sites,header,List.mem_append] at hit ⊢
  split at hit
  · exact hit.imp_left Or.inl
  exact hit.imp_left Or.inr

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (high : Bool) (h : Ready rs s) :
    (contract (GF := GF) cpu high s rs).Valid phys K cpu cfg := by
  exact Route.valid cpu hc bank access (route high h)

end M0.Runtime.Metadata.Mark.Start
