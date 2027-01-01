import M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Double.Proof
import M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Link

/-! Both loop visits share the original instruction image. Repeated
instruction execution requires no duplicate code-window assumption. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Double
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State} {base sp start : PAddr}

theorem included : code (sequence ++ write) ⊆
    code (((align ++ probe) ++ (clear ++ raise)) ++ write) := by
  have test : code Inside.test ⊆ code probe :=
    retryIncluded .base (.large .third)
  intro row hit
  simp only [sequence,Early.code,List.map_append,List.mem_append] at hit ⊢
  rcases hit with (common | retry | clearTag | level) | last
  · exact .inl common
  · exact .inl (.inl (.inr (test retry)))
  · exact .inl (.inr (.inl clearTag))
  · exact .inl (.inr (.inr level))
  exact .inr last

open Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s base sp start) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) Boundary.rows
      (jumpPc (s.regs.get 1)) (t.own cpu) ∧ Post s t base sp start := by
  have initial := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (prepareRun h.toReadyAt)
  have scale := Buddy.shiftAt cpu hc access shiftPC 11 16 11 shift
    (s := prepared s sp start .base (.large .third)) (v := Page.base.word) (strideAt .base)
  obtain ⟨t,last,out⟩ := finish h
  have final := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ last
  exact ⟨_,(initial.append scale).append (Replay.Program.embedTransition final included),out⟩

theorem valid (h : Ready s base sp start) :
    (contract (GF := GF) cpu s base sp start).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Double
