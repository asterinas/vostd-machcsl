import M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Proof
import M0.Runtime.Program

/-! The machine executes the body once. A nonzero next index at
the second level exits through the same store and return sequence. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State} {base sp start : PAddr} {l g : Page}

theorem retryIncluded (l g : Page) : code (retry l g) ⊆ code probe := by
  rw [show probe = Inside.setup ++ Inside.test by kernel_rfl]
  unfold retry
  split
  · simp only [Early.code,List.map_append]
    exact List.subset_append_right ..
  exact List.nil_subset _

theorem included (l g : Page) :
    code (((align ++ probe) ++ (clear ++ raise)) ++ (retry l g ++ write)) ⊆
    code (((align ++ probe) ++ (clear ++ raise)) ++ write) := by
  intro row hit
  simp only [Early.code,List.map_append,List.mem_append] at hit ⊢
  rcases hit with common|back|last
  · exact .inl common
  · exact .inl (.inl (.inr (retryIncluded l g back)))
  exact .inr last

open Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem runAt (h : ReadyAt s base sp start l g) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (jumpPc (s.regs.get 1)) (t.own cpu) ∧
      PostAt s t base sp start l g := by
  have initial := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (prepareRun h.toReadyAt)
  have scale := Buddy.shiftAt cpu hc access shiftPC 11 16 11 shift
    (s := prepared s sp start l g) (v := l.word) (strideAt l)
  obtain ⟨t,last,out⟩ := finish h
  have final := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ last
  exact ⟨_,(initial.append scale).append (Replay.Program.embedTransition final (included l g)),out⟩

theorem validAt (h : ReadyAt s base sp start l g) :
    (contractAt (GF := GF) cpu s base sp start l g).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := runAt cpu hc image access h
  unfold Binary.Contract.Valid
  dsimp only [contractAt]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

theorem run (h : Ready s base sp start g) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (jumpPc (s.regs.get 1)) (t.own cpu) ∧
      Post s t base sp start g := runAt cpu hc image access h

theorem valid (h : Ready s base sp start g) :
    (contract (GF := GF) cpu s base sp start g).Valid phys K cpu cfg :=
  validAt cpu hc image access h

end M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary
