import M0.Runtime.Kspace.Table.DirectMap.Forward.Inside.Proof

/-! Move to the next slot of a nested table and return to the live caller. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Inside
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s t : State} {base sp start : PAddr} {l : Page} {g : Depth}

open Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem run (h : Ready s base sp start l g) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) insideRows (jumpPc (s.regs.get 1)) (t.own cpu) ∧
      Post s t base sp start l := by
  have initial := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (prepareRun h.toReadyAt)
  have scale := Buddy.shiftAt cpu hc access shiftPC 11 16 11 shift
    (s := prepared s sp start l g) (v := l.word) (strideAt l)
  obtain ⟨t,last,out⟩ := finish h
  have final := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ last
  exact ⟨_,(initial.append scale).append final,out⟩

theorem valid (h : Ready s base sp start l g) :
    (contract (GF := GF) cpu s base sp start l).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.Forward.Inside
