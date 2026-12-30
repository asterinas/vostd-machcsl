import M0.Runtime.Kspace.Pool.Search.Probe

/-! The selected bucket is the first nonzero count at or above the
request. Each iteration visits the same decoded sites while consuming
one order. The last iteration can return without reading another word. -/
namespace M0.Runtime.Kspace.Pool.Search
open MachCSL M0.Early M0.Mapped Allocation Metadata Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {s : State} {p base : PAddr} {counts : Nat → PAddr} {bank : RamBank}
    {n req k : Nat} {c : Code}

local macro "part" : tactic => `(tactic| (intro a ha; simp only [Code.sites,List.mem_append] at ha ⊢; grind))

private theorem scan {u : State} {i : Nat} (link : Linked p n c) (accept : Accept p c req n k)
    (h : Ready bank base counts req n s) (select : First counts req n k)
    (cur : Cursor s u base n i) (lo : req < i) (hi : i < n) (le : i ≤ k) :
    ∃ t ys, ys ⊆ c.sites ∧ Early.run (p+0x1b0) u ys bank = some (exitPC p n k,t) ∧
      Post n k s t := by
  obtain ⟨v,probe,read⟩ := probeStep link h cur (Nat.le_of_lt lo) hi
  by_cases hit : i = k
  · subst i
    rw [ite_eq_left (select.nonzero hi)] at probe
    obtain ⟨t,check,done⟩ := acceptStep link accept read lo hi bank
    rw [exitPC,ite_eq_left hi]
    exact ⟨t,c.probe ++ c.accept,by part,run_chain probe check,done⟩
  have empty := select.skipped i (Nat.le_of_lt lo) (by omega)
  rw [ite_eq_right (show ¬ counts i ≠ 0 from fun e => e empty)] at probe
  obtain ⟨w,advance,after⟩ := advanceStep link read (by omega) hi bank
  by_cases more : i+1 < n
  · rw [ite_eq_left more] at advance
    obtain ⟨t,ys,sub,rest,done⟩ := scan link accept h select after (by omega) more (by omega)
    exact ⟨t,(c.probe ++ c.advance) ++ ys,List.append_subset.mpr ⟨by part,sub⟩,
      run_chain (run_chain probe advance) rest,done⟩
  rw [ite_eq_right more] at advance
  have exhausted : ¬ k < n := by omega
  rw [exitPC,ite_eq_right exhausted]
  exact ⟨w,c.probe ++ c.advance,by part,run_chain probe advance,
    after.toPreserved,fun found => False.elim (exhausted found)⟩
termination_by n - i

/-- The special order-zero load and the indexed load share the same
loop, including the immediate-hit and last-bucket exits. -/
theorem runWithFirst {u : State} {pc : PAddr} {first : List Site}
    (link : Linked p n c) (accept : Accept p c req n k)
    (h : Ready bank base counts req n s) (select : First counts req n k)
    (read : Early.run pc s first bank =
      some ((if counts req ≠ 0 then foundPC p else p+0x19e),u)) (start : Start s u base req) :
    ∃ t ys, ys ⊆ first ++ c.sites ∧ Early.run pc s ys bank = some (exitPC p n k,t) ∧
      Post n k s t := by
  by_cases hit : req = k
  · subst k
    rw [ite_eq_left (select.nonzero h.small)] at read
    rw [exitPC,ite_eq_left h.small]
    exact ⟨u,first,by part,read,start.toPreserved,fun _ => start.current⟩
  have later := Nat.lt_of_le_of_ne select.lower hit
  rw [ite_eq_right (show ¬ counts req ≠ 0 from fun e => e (select.skipped req (Nat.le_refl _) later))] at read
  obtain ⟨v,check,checked⟩ := checkStep link start h.small bank
  by_cases last : req+1 = n
  · rw [ite_eq_left last] at check
    have exhausted : ¬ k < n := by omega
    rw [exitPC,ite_eq_right exhausted]
    exact ⟨v,first ++ c.check,by part,run_chain read check,
      checked.toPreserved,fun found => False.elim (exhausted found)⟩
  rw [ite_eq_right last] at check
  obtain ⟨w,setup,cur⟩ := setupStep link h checked
  obtain ⟨t,ys,sub,rest,done⟩ := scan link accept h select cur (Nat.lt_succ_self _)
    (Nat.lt_of_le_of_ne h.small last) later
  exact ⟨t,(first ++ c.check ++ c.setup) ++ ys,List.append_subset.mpr
      ⟨by part,fun _ hit => List.mem_append_right _ (sub hit)⟩,
    run_chain (run_chain (run_chain read check) setup) rest,done⟩

/-- Any bank supporting the count reads suffices. A client may supply
a known first match instead of evaluating `first` in the kernel. -/
theorem runIn (link : Linked p n c) (accept : Accept p c req n k)
    (h : Ready bank base counts req n s) (select : First counts req n k) :
    ∃ t ys, ys ⊆ c.sites ∧ Early.run (entry p) s ys bank = some (exitPC p n k,t) ∧
      Post n k s t := by
  obtain ⟨u,read,start⟩ := firstStep link h
  obtain ⟨t,ys,sub,exec,done⟩ := runWithFirst link accept h select read start
  exact ⟨t,ys,sub.trans (by part),exec,done⟩

theorem run (link : Linked p n c) (accept : Accept p c req n k)
    (h : Ready imageBank base counts req n s) (select : First counts req n k) :
    ∃ t, Route c.sites (entry p) s (exitPC p n k) t ∧ Post n k s t := by
  obtain ⟨t,ys,sub,exec,done⟩ := runIn link accept h select
  exact ⟨t,⟨ys,sub,exec⟩,done⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : bank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (link : Linked p n c) (accept : Accept p c req n k)
    (h : Ready bank base counts req n s) (select : First counts req n k) :
    (contract (GF := GF) cpu p c n k s).Valid phys K cpu cfg := by
  obtain ⟨t,ys,sub,exec,done⟩ := runIn link accept h select
  have path := Early.run_pathWith covered cpu cfg hc access _ _ _ _ _ exec
  unfold Binary.Contract.Valid
  dsimp only [contract,Borrow.Segment.contract]
  apply Binary.path.consequence (Replay.Program.embedTransition path (List.map_subset _ sub)) .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact done

end M0.Runtime.Kspace.Pool.Search
