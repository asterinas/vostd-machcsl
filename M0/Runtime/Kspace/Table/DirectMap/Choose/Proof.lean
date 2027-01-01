import M0.Runtime.Kspace.Table.DirectMap.Candidate

/-! Follow every retry in the machine loop. A size failure bypasses
the mask instructions. An alignment failure executes the mask and
branches before the unconditional jump. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Choose
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {s t : State} {d : Nat} {pa va n : PAddr} {l k q : Page}

variable {c : Mapper}

theorem checkSubset : code (checking c) ⊆ code (Mapper.align c) :=
  List.map_subset _ (List.take_subset _ _)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem retry (h : Candidate c s d pa va n l) (miss : ¬l.Fits pa va n) (step : Down l k) :
    ∃ t, Binary.path phys K cpu cfg (Mapper.levelPC c) (s.own cpu) (Mapper.selectRows c) (Mapper.levelPC c) (t.own cpu) ∧
      Candidate c t d pa va n k ∧ t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 ∧ savedBounds t = savedBounds s := by
  by_cases short : n.ult l.word = true
  · have first := probePath c cpu hc image access h.level h.stride h.size short
    have tried := preserved h true
    have more := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (decrease tried step)
    refine ⟨_,Replay.Program.embedTransition (first.append more) ?_,lowered tried k,rfl,rfl,rfl⟩
    intro i hi
    simp only [Mapper.selectRows,List.mem_append] at hi ⊢
    grind only
  have ok := Bool.eq_false_iff.mpr short
  have bad : l.mask pa va ≠ 0 := fun e => miss ⟨ok,e⟩
  have first := probePath c cpu hc image access h.level h.stride h.size ok
  have tried := preserved h false
  have check := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (missRun tried rfl bad)
  have seen := testedCandidate tried (l.mask pa va)
  have more := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (decrease seen step)
  refine ⟨_,Replay.Program.embedTransition ((first.append check).append more) ?_,lowered seen k,rfl,rfl,rfl⟩
  intro i hi
  have subset : i ∈ code (checking c) → i ∈ code (Mapper.align c) := fun m => checkSubset m
  simp only [Mapper.selectRows,List.mem_append] at hi ⊢
  grind only

theorem search (h : Candidate c s d pa va n l) (plan : Picks pa va n l q) :
    ∃ t, Binary.path phys K cpu cfg (Mapper.levelPC c) (s.own cpu) (Mapper.selectRows c) (Mapper.advancePC c) (t.own cpu) ∧
      Invoke.Next.ReadyAt c t d pa va n q ∧ t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 ∧ savedBounds t = savedBounds s := by
  induction plan generalizing s with
  | accept fit =>
    have test := probePath c cpu hc image access h.level h.stride h.size fit.1
    have ok := preserved h false
    have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (alignRun ok rfl fit.2)
    refine ⟨_,Replay.Program.embedTransition (test.append last) ?_,readyToMap ok rfl,rfl,rfl,rfl⟩
    intro i hi
    simp only [Mapper.selectRows,List.mem_append] at hi ⊢
    grind only
  | retry miss step _ ih =>
    obtain ⟨u,path,reduced,same,gp,bounds⟩ := retry cpu hc image access h miss step
    obtain ⟨t,rest,out,eq,kept,saved⟩ := ih reduced
    refine ⟨t,Replay.Program.embedTransition (path.append rest) ?_,out,eq.trans same,kept.trans gp,saved.trans bounds⟩
    exact fun i hi => (List.mem_append.mp hi).elim id id

theorem runAt (h : ReadyAt c s d pa va n) (nz : va ≠ 0) (base : Page.base.Fits pa va n) :
    ∃ t, Binary.path phys K cpu cfg (Mapper.choosePC c) (s.own cpu) (Mapper.selectRows c) (Mapper.advancePC c) (t.own cpu) ∧
      Invoke.Next.ReadyAt c t d pa va n (largest pa va n) ∧ t.mem = s.mem ∧
      t.regs.get 3 = s.regs.get 3 ∧ savedBounds t = savedBounds s := by
  have init := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (chooseRun h nz)
  obtain ⟨t,path,out,same,gp,bounds⟩ := search cpu hc image access (chosen h) (picks base)
  refine ⟨t,Replay.Program.embedTransition (init.append path) ?_,out,same,gp,bounds⟩
  intro i hi
  simp only [Mapper.selectRows,List.mem_append] at hi ⊢
  grind only

theorem run (h : Ready s d pa va n) (nz : va ≠ 0) (base : Page.base.Fits pa va n) :
    ∃ t, Binary.path phys K cpu cfg choosePC (s.own cpu) selectRows advancePC (t.own cpu) ∧
      Invoke.Next.Ready t d pa va n (largest pa va n) ∧ t.mem = s.mem ∧
      t.regs.get 3 = s.regs.get 3 ∧ savedBounds t = savedBounds s :=
  runAt cpu hc image access h nz base

end M0.Runtime.Kspace.Table.DirectMap.Choose
