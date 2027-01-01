import M0.Runtime.Kspace.Table.DirectMap.Forward.Proof
import M0.Runtime.Kspace.Table.DirectMap.Forward.Return
import M0.Runtime.FrameAllocator.Buddy.Shift

/-! Link the machine shift to the checked cursor stride and return
with the new position. Only the link spill and the position are
written along this path. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s t : State} {base sp start : PAddr} {l : Depth}

theorem finish {l : Page} (h : ReadyAt s base sp start l l) :
    ∃ t, Early.run alignPC (shifted s sp start l l) (align ++ write) imageBank =
      some (jumpPc (s.regs.get 1),t) ∧ PostAt s t base sp start l := by
  have edit := edits s sp
  obtain ⟨t,path,out⟩ := Return.run (aligned s sp start l l) base (advanceAt start l) sp
    (s.regs.get 1) h.cursor rfl rfl ⟨h.ok,same h.free _⟩ h.value.1
    (edit.has ⟨_,h.value.2⟩) (.inr h.below)
  refine ⟨t,Early.run_chain (alignRun s sp start l l
      (jump := true) (by simp [bcond,BitVec.ult])) path,
    out.stack,out.ra,out.read,?_,_,edit,out.writes⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨h₁,h₂,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := hk
  rw [out.keeps k (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]; exact ⟨h₁,h₂⟩)]
  simp only [aligned,shifted,prepared,loaded,sized,pushed,State.set,RegMap.get,RegMap.set,
    ite_eq_right h₂,ite_eq_right h₁₁,ite_eq_right h₁₂,ite_eq_right h₁₃,
    ite_eq_right h₁₄,ite_eq_right h₁₅,ite_eq_right h₁₆]

theorem strideAt (l : Page) :
    (4096 : PAddr) <<< Sail.BitVec.extractLsb l.count 5 0 = l.word := by
  cases l with
  | base => decide +kernel
  | large d => cases d <;> decide +kernel

theorem directStart (l : Depth) : advance (direct 0) l = direct l.word := by
  cases l <;> decide +kernel

open Iris.BI Iris.ProofMode
variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem runAt {l : Page} (h : ReadyAt s base sp start l l) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (jumpPc (s.regs.get 1)) (t.own cpu) ∧
      PostAt s t base sp start l := by
  have initial := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (prepareRun h)
  have scale := Buddy.shiftAt cpu hc access shiftPC 11 16 11 shift
    (s := prepared s sp start l l) (v := l.word) (strideAt l)
  obtain ⟨t,last,out⟩ := finish h
  have final := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ last
  exact ⟨_,(initial.append scale).append final,out⟩

theorem run (h : Ready s base sp start l) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (jumpPc (s.regs.get 1)) (t.own cpu) ∧
      Post s t base sp start l :=
  runAt cpu hc image access h

theorem valid (h : Ready s base sp start l) :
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

end M0.Runtime.Kspace.Table.DirectMap.Forward
