import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ChildProof

/-! Iterate through the final base-page suffix. The loop terminates
at the cursor destructor with the exclusive end in a0 and the exact
child-table bytes. The first iteration may be the last. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

variable {child : PAddr} {i : Nat}

structure ChildComplete (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  published : ∃ z, Published img b s z r a word
  limit : t.regs.get 10 = b.limit
  ready : ChildReady b t (nestedPage b r a) word (childSlots b)

theorem ChildReady.finished (h : ChildReady b t child word (childSlots b))
    (base : Cursor.Range b.limit) : t.regs.get 10 = b.limit := by
  obtain ⟨_,post⟩ := h.test
  exact (finishedFields post (childRange base (Nat.le_refl _)) (childEnd base).1).2

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem childLoop (h : ChildReady b s child word i) (more : residue b ≠ 0) (hi : i ≤ childSlots b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Loop.targetPC (childLeft b i))
      iprop(s.own cpu ∗ block child 4096 (childPages b word i)) continuedRows Loop.finishedPC
      iprop(∃ z : State, ⌜ChildReady b z child word (childSlots b)⌝ ∗
        z.own cpu ∗ block child 4096 (childPages b word (childSlots b))) := by
  generalize eq : childSlots b - i = n
  induction n generalizing i s with
  | zero =>
    have last : i = childSlots b := by omega
    subst i
    have path := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
      cpu cfg Loop.finishedPC iprop(s.own cpu ∗ block child 4096 (childPages b word (childSlots b)))
    rw [Loop.targetPC,ite_eq_left (childEnd (Cursor.Range.ofPlan p cov)).1]
    refine Replay.Program.embedTransition ?_ (List.nil_subset _)
    apply path.consequence .rfl
    iintro H
    iexists s
    iframe H
    ipureintro
    exact h
  | succ n ih =>
    have less : i < childSlots b := by omega
    have one := childStep (rsw := rsw) cpu hc image p cov ram h more less
    have path := one.bind
      (own := fun z : State => iprop(z.own cpu ∗ block child 4096 (childPages b word (i+1))))
      (fun _ ready => ih ready less (by omega))
    exact Replay.Program.embedTransition path fun _ hit => (List.mem_append.mp hit).elim id id

theorem childAll (state : Ready img b s r a word (slots b)) (h : Published img b s z r a word)
    (more : residue b ≠ 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Vacancy.resumePC
      iprop(z.own cpu ∗ block (nestedPage b r a) 4096 (fun _ => 0)) continuedRows Loop.finishedPC
      iprop(∃ t : State, ⌜ChildComplete img b s t r a word⌝ ∗ t.own cpu ∗
        block (nestedPage b r a) 4096 (childPages b word (childSlots b))) := by
  have base := Cursor.Range.ofPlan p cov
  have start := childRun (rsw := rsw) cpu hc image p cov ram h more
  refine Replay.Program.embedTransition
    (xs := childRunRows ++ ((moveRows ++ DirectMap.Loop.rows) ++ continuedRows)) ?_ ?_
  · refine start.bind (ys := (moveRows ++ DirectMap.Loop.rows) ++ continuedRows)
      (own := fun t : State => iprop(t.own cpu ∗ block (nestedPage b r a) 4096 (childTable b word))) ?_
    intro t written
    obtain ⟨v,ret,out⟩ := childReturn (rsw := rsw) cpu hc image p cov state written more
    have loop := childLoop (rsw := rsw) cpu hc image p cov ram out.ready more (childPositive base more)
    rw [childFirst] at loop
    apply ((ret.frame _).append loop).consequence .rfl
    iintro ⟨%y,%ready,Hy,Htable⟩
    iexists y
    iframe Hy Htable
    ipureintro
    exact ⟨⟨z,h⟩,ready.finished base,ready⟩
  intro row hit
  rcases List.mem_append.mp hit with head | tail
  · exact childRunIncluded head
  exact (List.mem_append.mp tail).elim (fun h => moveIncluded h) id

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
