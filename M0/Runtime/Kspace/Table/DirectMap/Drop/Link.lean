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


variable {g : Pack.Guard} {lo hi : PAddr}

theorem runBodyAt (h : ReadyAt s d a g lo hi) (cursor : s.regs.get 10 = base d) :
    ∃ t, Binary.path phys K cpu cfg bodyPC (s.own cpu) bodyRows exitPC (t.own cpu) ∧
      PostAt s t d a g lo hi (s.regs.get 1) := by
  obtain ⟨sites,u,beginRun,primed,included⟩ := prepareRun h cursor
  have beginPath := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ beginRun
  have limitPath := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (takeGuard h primed)
  have scale := Buddy.shiftAt cpu hc access shiftPC 11 15 11 shift
    (s := prepared u d a g lo hi) (v := Cursor.Lock.alignedMaskAt g.level) rfl
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (restoreRun h primed)
  refine ⟨_,?_,post h primed⟩
  apply Replay.Program.embedTransition ((beginPath.append limitPath).append (scale.append last))
  intro row hit
  simp only [bodyRows,List.mem_append] at hit ⊢
  rcases hit with (early | middle) | tail
  · have mem := included early
    rcases List.mem_append.mp mem with before | check
    · exact .inl (.inl (List.mem_append.mp before))
    exact .inl (.inr (by
      simp only [after,code,List.map_append,List.mem_append]
      exact .inl (.inl check)))
  · refine .inl (.inr ?_)
    simp only [after,code,List.map_append,List.mem_append] at middle ⊢
    exact middle.imp_left (fun h => .inr h)
  exact .inr tail

theorem runFrom {pc tmp : PAddr} {sites : List Site} (h : ReadyAt s d a g lo hi)
    (setup : Early.run pc s sites imageBank = some (bodyPC,incoming s d tmp ra)) :
    ∃ t, Binary.path phys K cpu cfg pc (s.own cpu) (code sites ++ bodyRows) exitPC (t.own cpu) ∧
      PostAt s t d a g lo hi ra := by
  have step := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ setup
  obtain ⟨t,path,out⟩ := runBodyAt cpu hc image access (h.enter tmp ra) rfl
  exact ⟨t,step.append path,PostAt.call out⟩

theorem runAt (h : ReadyAt s d a g lo hi) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      PostAt s t d a g lo hi returnPC :=
  runFrom cpu hc image access h (tmp := PcRel.upper callPC bodyPC) (callRun h.stack)

theorem runBody (h : Ready s d a limit) (cursor : s.regs.get 10 = base d) :
    ∃ t, Binary.path phys K cpu cfg bodyPC (s.own cpu) bodyRows exitPC (t.own cpu) ∧
      Post s t d a limit (s.regs.get 1) := by
  obtain ⟨t,path,out⟩ := runBodyAt cpu hc image access h.toAt cursor
  exact ⟨t,path,Post.ofAt h out⟩

theorem run (h : Ready s d a limit) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t d a limit := by
  obtain ⟨t,path,out⟩ := runAt cpu hc image access h.toAt
  exact ⟨t,path,Post.ofAt h out⟩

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
