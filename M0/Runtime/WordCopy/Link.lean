import M0.Runtime.WordCopy.Frame
import M0.Runtime.WordCopy.Proof

/-! Execute an aligned high-mapping copy through the ordinary call
and return path. The mapping resource is supplied by the caller. -/
namespace M0.Runtime.WordCopy
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Iris
open Geometry.Move (Call)
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {dst src : PAddr} {n i : Nat} {c : Call}

open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (p : Plan b) (ram : b.ram.Within machine.ram)
include hc image access p ram

theorem run (h : Ready s dst src n) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows
      (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post s t dst src n := by
  obtain ⟨v,enter,w,dest,source,same⟩ := Frame.enter h.args
  obtain ⟨u,copy,hold,moved⟩ := bodyPath cpu hc access p ram h w dest source same
  obtain ⟨t,leave,back,mem⟩ := Frame.leave hold
  have first := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ enter
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ leave
  refine ⟨t,?_,post p h back (by rw [mem]; exact moved)⟩
  simp only [rows,sites,code,List.map_append]
  exact (first.append copy).append last

theorem valid (h : Ready s dst src n) :
    (contract (GF := GF) cpu s dst src n).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access p ram h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.WordCopy
