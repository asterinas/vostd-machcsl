import M0.Runtime.Kspace.Table.Boot.Linear.Step

/-! Iterate until every complete 1 GiB chunk has been installed.
The last selector test is part of the execution. It either exits the
loop or issues the first request that needs a smaller page. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {origin : Memory} {gp : PAddr} {b : BootConfig} {s t u v : State} {a word : PAddr} {i j : Nat}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (small : Cursor.wide b.limit = false)
include hc image p cov ram small

omit hc image p cov ram small [Board] [BootWindow] [CurCtx] in
theorem loopSites : DirectMap.Loop.rows ⊆ rows := by
  intro x hx
  simp only [rows,inspectRows,List.mem_append,hx,true_or]

omit ram small in
theorem last (h : Ready origin b s a word (count b) gp) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(s.own cpu ∗ block (a+4096) 4096 (table word (count b))) rows (terminal b)
      iprop(∃ t : State, ⌜Done origin b t a word gp ∧ savedBounds t = savedBounds s⌝ ∗
        t.own cpu ∗ block (a+4096) 4096 (table word (count b))) := by
  obtain ⟨t,path,out⟩ := DirectMap.Loop.run cpu hc image (Tree.access cpu hc b rsw)
    h.loop (range (Cursor.Range.ofPlan p cov) (Nat.le_refl _))
  have live : Live origin b t.mem a word (count b) := by
    have act := out
    unfold Loop.Post at act
    split at act
    · subst t
      exact h.live
    exact h.live.sent p act
  apply Replay.Program.embedTransition _ (fun _ hx => loopSites hx)
  apply (path.frame _).consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact ⟨⟨live,s,h,out⟩,Loop.post_saved out⟩

theorem run (h : Ready origin b s a word i gp) (hi : i ≤ count b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.returnPC
      iprop(s.own cpu ∗ block (a+4096) 4096 (table word i)) rows (terminal b)
      iprop(∃ t : State, ⌜Done origin b t a word gp ∧ savedBounds t = savedBounds s⌝ ∗
        t.own cpu ∗ block (a+4096) 4096 (table word (count b))) := by
  generalize saved : savedBounds s = bounds
  generalize hk : count b - i = k
  induction k generalizing i s with
  | zero =>
    have eq : i = count b := by omega
    subst i
    rw [← saved]
    exact last cpu hc image p cov h
  | succ k ih =>
    have less : i < count b := by omega
    have first := step (rsw := rsw) cpu hc image p cov ram small h less
    have path := first.bind
      (own := fun t : State => iprop(t.own cpu ∗ block (a+4096) 4096 (table word (i+1))))
      (fun t ready => ih ready.1 less (ready.2.trans saved) (by omega))
    exact Replay.Program.embedTransition path fun _ hit => (List.mem_append.mp hit).elim id id

theorem valid (h : Ready origin b s a word i gp) (hi : i ≤ count b) :
    (contract (GF := GF) cpu origin b s a word i gp).Valid phys (Tree.token cpu b rsw) cpu cfg :=
  run cpu hc image p cov ram small h hi

end M0.Runtime.Kspace.Table.Boot.Linear
