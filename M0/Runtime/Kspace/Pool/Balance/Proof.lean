import M0.Runtime.Kspace.Pool.Balance.Direction
import M0.Runtime.Kspace.Pool.Balance.Amount
import M0.Runtime.Early.EarlyPreserve

/-! Select a transfer direction and order or return without any
transfer. No instruction on these paths writes memory. -/
namespace M0.Runtime.Kspace.Pool.Balance
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata

set_option maxHeartbeats 3400000
set_option maxRecDepth 65536

variable {s t : State} {p : Inputs} {d : Bool}

def Dispatch (t : State) (p : Inputs) (d : Bool) :=
  t.regs.get 10 = p.source d ∧ t.regs.get 11 = p.dest d ∧ t.regs.get 12 = p.order d

theorem orderedAt {held : Bool} (d : Bool)
    (ready : OrderArgs (prepared s p d) p d held) :
    ∃ u xs, xs ⊆ (count d ++ zero d) ∧
      Early.run (beginPC d) (sized s p d) (beginMove d ++ xs) imageBank = some (afterCount d held,u) ∧
      u.mem = s.mem ∧ Value u p d := by
  have step := prepareRun s p d
  have mem : (prepared s p d).mem = s.mem := by cases d <;> rfl
  by_cases empty : p.pages d = 0
  · obtain ⟨u,run,same,args⟩ := zeroAt ready empty
    rw [ite_eq_left empty] at step
    exact ⟨u,zero d,fun _ hi => List.mem_append_right _ hi,run_chain step run,same.trans mem,args⟩
  obtain ⟨u,run,same,args⟩ := countAt ready empty
  rw [ite_eq_right empty] at step
  exact ⟨u,count d,fun _ hi => List.mem_append_left _ hi,run_chain step run,same.trans mem,args⟩

private theorem ordered (h : Ready s p) (d : Bool) :
    ∃ u xs, xs ⊆ (count d ++ zero d) ∧
      Early.run (beginPC d) (sized s p d) (beginMove d ++ xs) imageBank = some (callPC d,u) ∧
      u.mem = s.mem ∧ Value u p d :=
  orderedAt d (preparedArgs h d).held

theorem dispatch (h : Ready s p) (d : Bool) :
    ∃ t xs, xs ⊆ direction d ∧
      Early.run (beginPC d) (sized s p d) xs imageBank = some (transferPC d,t) ∧
      t.mem = s.mem ∧ Dispatch t p d := by
  obtain ⟨u,xs,sub,run,mem,args⟩ := ordered h d
  have jump := callRun args (mem.symm ▸ h.guard)
  refine ⟨entered u p d,(beginMove d ++ xs) ++ call d,
    List.append_subset.mpr ⟨?_,?_⟩,run_chain run jump,?_,?_⟩
  · intro i hi
    exact List.mem_append_left _ ((List.mem_append.mp hi).elim
      (List.mem_append_left _) (fun h => List.mem_append_right _ (sub h)))
  · exact fun _ hi => List.mem_append_right _ hi
  · cases d <;> exact mem
  · cases d
    · exact ⟨args.pool,rfl,args.order⟩
    · exact ⟨rfl,rfl,args.order⟩

private theorem registers : ∀ k : BitVec 5, k ≠ 0 → k ∉ [5,6,10,11,12,13,14,15,16,17] →
    keeps k after = true := by decide +kernel

theorem preservedAfter {xs : List Site} {pc : PAddr} (sub : xs ⊆ after)
    (run : Early.run testPC (divided s p) xs imageBank = some (pc,t)) :
    ∀ k : BitVec 5, k ∉ [5,6,10,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k := by
  intro k hk
  by_cases zero : k = 0
  · subst k; rfl
  have keep : keeps k xs = true :=
    List.all_eq_true.mpr fun _ hi => List.all_eq_true.mp (registers k zero hk) _ (sub hi)
  refine (run_preserves keep run).trans ?_
  have a : k ≠ 12 := fun eq => hk (by rw [eq]; decide)
  have b : k ≠ 13 := fun eq => hk (by rw [eq]; decide)
  have c : k ≠ 14 := fun eq => hk (by rw [eq]; decide)
  have d : k ≠ 15 := fun eq => hk (by rw [eq]; decide)
  simp only [divided,loaded,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
    ite_eq_right c,ite_eq_right d]

theorem postOf {xs : List Site} (sub : xs ⊆ after)
    (run : Early.run testPC (divided s p) xs imageBank = some (p.exitPC s,t))
    (mem : t.mem = s.mem) (args : ∀ d, p.move = some d → Dispatch t p d) : Post s t p :=
  ⟨mem,preservedAfter sub run,args⟩

def choice (d : Bool) := if d then low else high

theorem chooseAt (pool : s.regs.get 10 = p.pool)
    (available : PadIntegral.Read imageBank s.mem (p.pool + 0x240) 8 p.held) :
    ∃ d, Early.run testPC (divided s p) (test ++ choice d) imageBank =
      some (if p.move = none then retPC else beginPC d,sized s p d) ∧
      (p.move = none ∨ p.move = some d) := by
  have step := testAt pool available
  by_cases large : p.upper ≤ p.held
  · rw [ite_eq_left large] at step
    refine ⟨false,?_,?_⟩
    · have run := run_chain step (highRun s p)
      rw [Inputs.move,ite_eq_left large]
      by_cases z : p.held = 0 <;> simpa only [choice,Bool.false_eq_true,ite_false,z,ite_true,
        ite_eq_left,ite_eq_right,reduceCtorEq] using run
    · rw [Inputs.move,ite_eq_left large]
      split <;> simp
  rw [ite_eq_right large] at step
  refine ⟨true,?_,?_⟩
  · have run := run_chain step (lowRun s p)
    rw [Inputs.move,ite_eq_right large]
    by_cases z : p.lower ≤ p.held <;> simpa only [choice,z,ite_true,ite_false,ite_eq_left,
      ite_eq_right,reduceCtorEq] using run
  · rw [Inputs.move,ite_eq_right large]
    split <;> simp

theorem finish (h : Ready s p) :
    ∃ t xs, xs ⊆ after ∧ Early.run testPC (divided s p) xs imageBank = some (p.exitPC s,t) ∧
      Post s t p := by
  obtain ⟨d,step,route⟩ := chooseAt h.pool h.available
  have base : test ++ choice d ⊆ after := by
    cases d <;> intro i hi <;>
      simp only [after,choice,List.mem_append,ite_true,Bool.false_eq_true,ite_false] at hi ⊢ <;> grind
  rcases route with stay | transfer
  · rw [ite_eq_left stay] at step
    have sub : test ++ choice d ++ ret ⊆ after :=
      List.append_subset.mpr ⟨base,fun _ hi => List.mem_append_right _ (List.mem_append_left _ hi)⟩
    have exit : jumpPc ((sized s p d).regs.get 1) = p.exitPC s := by
      rw [Inputs.exitPC,stay]; cases d <;> rfl
    have run := run_chain step (retRun _)
    rw [exit] at run
    exact ⟨_,_,sub,run,postOf sub run (by cases d <;> rfl) (by simp [stay])⟩
  have move : p.move ≠ none := by rw [transfer]; simp
  rw [ite_eq_right move] at step
  obtain ⟨t,xs,inside,jump,mem,args⟩ := dispatch h d
  have tail : direction d ⊆ after := by
    cases d <;> intro i hi <;> simp only [after,List.mem_append,hi,true_or,or_true]
  have sub := List.append_subset.mpr ⟨base,List.Subset.trans inside tail⟩
  have exit : transferPC d = p.exitPC s := by rw [Inputs.exitPC,transfer]
  have run := run_chain step jump
  rw [exit] at run
  refine ⟨_,_,sub,run,postOf sub run mem ?_⟩
  intro k g
  have eq := Option.some.inj (g.symm.trans transfer)
  exact eq.symm ▸ args

end M0.Runtime.Kspace.Pool.Balance
