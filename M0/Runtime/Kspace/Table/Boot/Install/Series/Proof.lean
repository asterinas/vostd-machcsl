import M0.Runtime.Kspace.Table.Boot.Install.Series.Enter
import M0.Runtime.Kspace.Table.Boot.Install.Leaf.Link

/-! Induct over the number of vacant leaves that still fit in the
current table. The lower-level page is owned for the entire run. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Series
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap Linear Linear.Fill
open Install.Leaf (cursorBase)
open PadIntegral (Read)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {s t u v w z : State} {m o : Memory}
    {pa va n a word : PAddr} {l g : Page} {i k j : Nat}

variable {q : Request}

variable {src : State}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem one (ok : Valid q) (pre : Prepared b q s i) (more : i < q.steps) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Check.entry
      iprop(s.own cpu ∗ block q.node 4096 (q.table i)) (oneRowsAt q.mapper) (q.pc (i+1))
      iprop(∃ u : State, ⌜Result b q s u (i+1)⌝ ∗ u.own cpu ∗ block q.node 4096 (q.table (i+1))) := by
  have store := Leaf.run (rsw := rsw) cpu hc image p cov ram pre.ready (vacant q i)
  refine store.bind (ys := finishRowsAt q.mapper)
    (own := fun v : State => iprop(v.own cpu ∗ block q.node 4096 (q.table (i+1)))) ?_
  intro v written
  obtain ⟨u,path,out⟩ := finish cpu hc image (Tree.access cpu hc b rsw) p ok more pre written
  apply (path.frame _).consequence .rfl
  iintro H
  iexists u
  iframe H
  ipureintro
  exact out

theorem step (ok : Valid q) (initial : Prepared b q s 0) (h : Result b q s t i)
    (some : 0 < i) (more : i < q.steps) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (q.pc i)
      iprop(t.own cpu ∗ block q.node 4096 (q.table i)) (rowsAt q.mapper) (q.pc (i+1))
      iprop(∃ u : State, ⌜Result b q s u (i+1)⌝ ∗ u.own cpu ∗ block q.node 4096 (q.table (i+1))) := by
  obtain ⟨v,call,ready,frame,saved⟩ := enter (rsw := rsw) cpu hc image p initial h.after h.frame ok some more
  have body := one (rsw := rsw) cpu hc image p cov ram ok ready more
  apply ((call.frame _).append body).consequence .rfl
  iintro ⟨%u,%out,Hu,Htable⟩
  iexists u
  iframe Hu Htable
  ipureintro
  exact ⟨out.after,(h.frame.trans frame).trans out.frame,
    fun old => (out.savedRoot saved).trans (h.savedRoot old)⟩

theorem repeatFrom (ok : Valid q) (initial : Prepared b q s 0) (h : Result b q s t i)
    (some : 0 < i) (le : i ≤ q.steps) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (q.pc i)
      iprop(t.own cpu ∗ block q.node 4096 (q.table i)) (rowsAt q.mapper) (q.pc q.steps)
      iprop(∃ u : State, ⌜Result b q s u q.steps⌝ ∗ u.own cpu ∗ block q.node 4096 (q.table q.steps)) := by
  generalize eq : q.steps - i = k
  induction k generalizing i t with
  | zero =>
    have last : i = q.steps := by omega
    subst i
    have done := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
      cpu cfg (q.pc q.steps) iprop(t.own cpu ∗ block q.node 4096 (q.table q.steps))
    refine Replay.Program.embedTransition ?_ (List.nil_subset _)
    apply done.consequence .rfl
    iintro H
    iexists t
    iframe H
    ipureintro
    exact h
  | succ k ih =>
    have more : i < q.steps := by omega
    have body := step (rsw := rsw) cpu hc image p cov ram ok initial h some more
    have path := body.bind
      (own := fun u : State => iprop(u.own cpu ∗ block q.node 4096 (q.table (i+1))))
      (fun _ out => ih out (by omega) more (by omega))
    exact Replay.Program.embedTransition path fun _ hit => (List.mem_append.mp hit).elim id id

end M0.Runtime.Kspace.Table.Boot.Install.Series
