import M0.Runtime.Kspace.Table.Cursor.Child.Proof

/-! An unchanged borrow of the level-three table covers three routes.
A previous level decision bypasses the test. Different indices take the
parent lock. Equal indices issue the acquire load from the empty page. -/
namespace M0.Runtime.Kspace.Table.Cursor.Child
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {b : BootConfig} {bank : RamBank} {s t u v : State} {a lo hi source limit : PAddr}
    {d i : Nat} {x : BitVec 32} {stop : Bool}

open Iris Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (ram : bank.Within machine.ram)
include hc image access ram

theorem same (h : Ready s a lo hi) (hit : slot lo = slot (hi + (-1)))
    (mapped : Memset.Region bank a 4096) :
    Binary.path phys K cpu cfg entry iprop(s.own cpu ∗ block a 4096 (fun _ => 0))
      probeRows takePC iprop((lower s a lo hi).own cpu ∗ block a 4096 (fun _ => 0)) := by
  have test := compareRun h
  rw [ite_eq_left hit] at test
  let z := located (compared s lo hi) a (slot lo)
  have before := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (Early.run_chain test (locateRun h))
  have load := Enter.lendPath cpu hc access ram (readRun (s := z) mapped (slotLt lo) rfl)
  have after := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ (emptyRun (s := loaded z) rfl)
  unfold probeRows
  rw [show code ((compare ++ locate) ++ read ++ empty) =
        (code (compare ++ locate) ++ code read) ++ code empty by simp only [code,List.map_append]]
  exact ((before.frame _).append load).append (after.frame _)

theorem run (stop : Bool) (h : Ready s a lo hi) (mapped : Memset.Region bank a 4096) :
    ∃ t, Binary.path phys K cpu cfg (Find.nextPC stop) iprop(s.own cpu ∗ block a 4096 (fun _ => 0))
      probeRows (target (descend stop lo hi)) iprop(t.own cpu ∗ block a 4096 (fun _ => 0)) ∧
      Probed s t lo (descend stop lo hi) := by
  cases stop with
  | true =>
    refine ⟨s,?_,fun _ _ => rfl,rfl,by simp [descend]⟩
    exact Replay.Program.embedTransition (Binary.done cpu cfg Lock.entry _) (by simp)
  | false =>
    by_cases hit : slot lo = slot (hi + (-1))
    · rw [show descend false lo hi = true by rw [descend,decide_eq_true hit]; rfl]
      exact ⟨lower s a lo hi,same cpu hc image access ram h hit mapped,lowerPost _ _ _ _⟩
    rw [show descend false lo hi = false by rw [descend,decide_eq_false hit]; rfl]
    have test := compareRun h
    rw [ite_eq_right hit] at test
    have first := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ test
    refine ⟨compared s lo hi,Replay.Program.embedTransition (first.frame _) ?_,skip s lo hi⟩
    intro z member
    simp only [probeRows,code,List.map_append,List.mem_append] at member ⊢
    exact .inl (.inl (.inl member))

theorem valid (stop : Bool) (h : Ready s a lo hi) (mapped : Memset.Region bank a 4096) :
    (contract (GF := GF) cpu s a lo hi stop).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc image access ram stop h mapped
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out


end M0.Runtime.Kspace.Table.Cursor.Child
