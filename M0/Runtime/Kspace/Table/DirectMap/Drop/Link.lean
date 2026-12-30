import M0.Runtime.Kspace.Table.DirectMap.Drop.Proof
import M0.Runtime.FrameAllocator.Buddy.Shift

/-! Link the variable-length tag loop against one copy of its ELF
window. The cursor destructor can also be entered independently
with an arbitrary return address supplied by a different caller. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.New
open PadIntegral (Read)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u : State} {a limit ra : PAddr} {d i : Nat} {m n : Memory}

open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem runBody (h : Ready s d a limit) (cursor : s.regs.get 10 = base d) :
    ∃ t, Binary.path phys K cpu cfg bodyPC (s.own cpu) bodyRows exitPC (t.own cpu) ∧
      Post s t d a limit (s.regs.get 1) := by
  have beginPath := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (prepareRun h cursor)
  have limitPath := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (takeGuard h cursor)
  have scale := Buddy.shiftAt cpu hc access shiftPC 11 15 11 shift
    (s := prepared s d a limit) (v := Cursor.Lock.alignedMask limit) rfl
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (restoreRun h)
  refine ⟨_,?_,post h⟩
  apply Replay.Program.embedTransition ((beginPath.append limitPath).append (scale.append last))
  intro row hit
  have parts : code (before ++ visits (Pack.selected limit)) =
      code before ++ code (visits (Pack.selected limit)) := by simp [code]
  simp only [parts,bodyRows,List.mem_append] at hit ⊢
  rcases hit with ((h | h) | h) | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr (clearSites _ h)))
  · exact .inl (.inr h)
  · exact .inr h

theorem run (h : Ready s d a limit) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t d a limit := by
  have step := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (callRun h.stack)
  obtain ⟨t,path,out⟩ := runBody cpu hc image access h.called rfl
  exact ⟨t,step.append path,Post.call out⟩

theorem valid (h : Ready s d a limit) :
    (contract (GF := GF) cpu s d a limit).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Table.DirectMap.Drop
