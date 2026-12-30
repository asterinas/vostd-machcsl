import M0.Runtime.Kspace.Pool.Balance.Unlocked.Link

/-! A local hit can still require rebalancing. Both transfer directions
compute their order before attempting to take the global lock. -/
namespace M0.Runtime.Kspace.Pool.Balance.Unlocked
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open Iris

set_option maxHeartbeats 2300000
set_option maxRecDepth 65536

def towardRows := code loadSites ++ [(divPC,divide)] ++ code after

structure Pending (s t : State) (p : Inputs) (d : Bool) : Prop extends Value t p d where
  mem : t.mem = s.mem
  keeps : ∀ k : BitVec 5, k ∉ [5,6,10,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k

variable {s : State} {p : Inputs} {d : Bool}

theorem prepare (h : Ready s p) (d : Bool) : OrderArgs (prepared s p d) p d false := by
  have flag : bcond .BNE (p.flag.setWidth 64) 2 = false := by rw [h.free]; rfl
  cases d <;> exact ⟨h.pool,h.slot,rfl,flag,rfl⟩

theorem orderPath (h : Ready s p) (step : p.move = some d) :
    ∃ t, Route after testPC (divided s p) (acquirePC d) t ∧ Pending s t p d := by
  obtain ⟨dir,check,route⟩ := chooseAt h.pool h.available
  have moving : p.move ≠ none := by rw [step]; simp
  have eq := Option.some.inj (step.symm.trans (route.resolve_left moving))
  subst dir
  rw [ite_eq_right moving] at check
  obtain ⟨t,xs,subset,go,mem,value⟩ := orderedAt d (prepare h d)
  have run := run_chain check go
  have path : (test ++ choice d) ++ (beginMove d ++ xs) ⊆ after := by
    have tail : direction d ⊆ after := by
      cases d <;> intro i hi <;> simp only [after,List.mem_append,hi,true_or,or_true]
    apply List.append_subset.mpr
    refine ⟨?_,List.Subset.trans ?_ tail⟩
    · cases d <;> intro i hi <;>
        simp only [after,choice,List.mem_append,ite_true,Bool.false_eq_true,ite_false] at hi ⊢ <;> grind
    exact fun _ hi => List.mem_append_left _ (List.append_subset.mpr
      ⟨fun _ w => List.mem_append_left _ w,fun _ w => List.mem_append_right _ (subset w)⟩ hi)
  exact ⟨t,⟨_,path,run⟩,value,mem,preservedAfter path run⟩

theorem toward [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready s p) (step : p.move = some d) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) towardRows (acquirePC d) (t.own cpu) ∧
      Pending s t p d := by
  have first := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (loadRun h)
  have div := Early.divuAt cpu hc access divPC 15 12 14 divide (s := loaded s p)
    (v := p.share) h.positive rfl
  obtain ⟨t,tail,post⟩ := orderPath h step
  exact ⟨t,(first.append div).append (tail.path cpu hc bank access),post⟩

end M0.Runtime.Kspace.Pool.Balance.Unlocked
