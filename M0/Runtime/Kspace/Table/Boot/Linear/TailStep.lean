import M0.Runtime.Kspace.Table.Boot.Linear.TailMove

/-! Re-enter the loop with one smaller leaf installed. A zero
remainder reaches the destructor. Otherwise the next mapping request
is prepared by the same selector that ran for the whole-GiB prefix. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 600000

variable {b : BootConfig} {s t u v z w : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}


structure Continued (img : Image) (b : BootConfig) (s u t : State) (r : FreeRAM)
    (a : PAddr) (x : BitVec 32) (word : PAddr) : Prop where
  trace : ∃ z, Moved img b s u z r a x word ∧ Loop.Post z t cursorDepth (tailEnd b) (tailLeft b)
  state : TailState img b t.mem r a word
  position : PadIntegral.Read imageBank t.mem (Stack.addr cursorDepth + 48 + 80) 8 (direct (tailEnd b))
  range : Loop.Range b.limit (tailEnd b) (tailLeft b)

theorem Moved.continued (out : Moved img b s u z r a x word) (p : Plan b) (cov : Descriptor.covered b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) (post : Loop.Post z t cursorDepth (tailEnd b) (tailLeft b)) :
    Continued img b s u t r a x word := by
  have state := out.state p cov entry small
  obtain ⟨pos,_,range⟩ := out.fields (Cursor.Range.ofPlan p cov) rest
  refine ⟨⟨z,out,post⟩,?_,?_,range⟩
  · unfold Loop.Post at post
    split at post
    · rw [post]; exact state
    obtain ⟨_,_,mem,_,sent⟩ := post
    rw [← mem] at state
    exact state.keep p sent.writes (by decide +kernel)
  unfold Loop.Post at post
  split at post
  · rw [post]; exact pos
  obtain ⟨_,_,mem,_,sent⟩ := post
  rw [← mem] at pos
  exact ⟨pos.1,sent.writes.keep pos.2 (by decide +kernel)⟩

theorem Continued.gp (out : Continued img b s u t r a x word) :
    t.regs.get 3 = KA.cpuLocal := by
  obtain ⟨_,move,post⟩ := out.trace
  obtain ⟨_,_,_,back,moved⟩ := move.trace
  exact (Loop.post_gp post).trans ((moved.keeps 3 (by decide)).trans back.gp)

theorem Continued.next (out : Continued img b s u t r a x word)
    (more : tailLeft b ≠ 0) :
    Loop.targetPC (tailLeft b) = KA.cursorMap ∧
    (∃ v, Invoke.Next.Ready v cursorDepth (tailEnd b) (direct (tailEnd b)) (tailLeft b)
        (Loop.selected (tailEnd b) (tailLeft b)) ∧
      Invoke.Next.Post v t cursorDepth (tailEnd b) (direct (tailEnd b)) (tailLeft b)
        (Loop.selected (tailEnd b) (tailLeft b))) ∧
    (t.regs.get 19).toNat < (tailLeft b).toNat ∧
    (t.regs.get 19).toNat + (Loop.selected (tailEnd b) (tailLeft b)).width = (tailLeft b).toNat := by
  obtain ⟨_,_,after⟩ := out.trace
  rw [Loop.Post,ite_eq_right more] at after
  have progress := after.progress out.range more
  obtain ⟨v,ready,_,_,sent⟩ := after
  exact ⟨ite_eq_right more,⟨v,ready,sent⟩,progress.2.2.1,progress.2.2.2.2⟩

theorem finishedFields {limit off n : PAddr}
    (after : Loop.Post z t cursorDepth off n) (bound : Loop.Range limit off n)
    (empty : n = 0) : Loop.targetPC n = Loop.finishedPC ∧ t.regs.get 10 = limit := by
  subst n
  rw [Loop.Post,ite_eq_left rfl] at after
  have equal : off = limit := BitVec.eq_of_toNat_eq bound.account
  exact ⟨ite_eq_left rfl,after ▸ (show (z.set 10 off).regs.get 10 = limit from equal)⟩

theorem Continued.finished (out : Continued img b s u t r a x word)
    (empty : tailLeft b = 0) :
    Loop.targetPC (tailLeft b) = Loop.finishedPC ∧ t.regs.get 10 = b.limit := by
  obtain ⟨_,_,after⟩ := out.trace
  exact finishedFields after out.range empty

def continuedRows := partialRows ++ Early.code Forward.probe

theorem moveIncluded : moveRows ++ DirectMap.Loop.rows ⊆ continuedRows := by
  intro i hi
  have linear (mem : i ∈ rows) : i ∈ continuedRows :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ mem))
  rcases List.mem_append.mp hi with step | again
  · rcases List.mem_append.mp step with exits | forward
    · exact linear (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ exits)))
    have shared : i ∈ Forward.rows ∨ i ∈ Early.code Forward.probe := by
      simp only [Forward.rows,Forward.insideRows,Early.code,List.map_append,List.mem_append] at forward ⊢
      grind only
    rcases shared with old | extra
    · exact linear (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ old)))
    exact List.mem_append_right _ extra
  apply linear
  simp only [rows,inspectRows,List.mem_append,again,true_or]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov

theorem testTail (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (resumed : Resumed img b s u t r a word) :
    ∃ z, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg PTE.Write.exitPC
      (t.own cpu) (moveRows ++ DirectMap.Loop.rows) (Loop.targetPC (tailLeft b)) (z.own cpu) ∧
      Continued img b s u z r a x word := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨v,exit,moved⟩ := moveTail cpu hc image access p cov entry small rest resumed
  obtain ⟨_,ready,range⟩ := moved.fields (Cursor.Range.ofPlan p cov) rest
  obtain ⟨z,again,post⟩ := DirectMap.Loop.run cpu hc image access ready range
  exact ⟨z,exit.append again,moved.continued p cov entry small rest post⟩

include ram
theorem continueTail (elf : Kspace.Next.ImageOK img) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg DirectMap.Enter.anotherPC
      iprop(u.own cpu ∗ pages b real r a word) continuedRows (Loop.targetPC (tailLeft b))
      iprop(∃ t : State, ⌜Continued img b s u t r a x word⌝ ∗ t.own cpu ∗ tailPages b real r a word) := by
  have path := toPartial (rsw := rsw) (real := real) cpu hc image p cov ram elf entry small rest
  have included : partialRows ++ (moveRows ++ DirectMap.Loop.rows) ⊆ continuedRows := by
    intro i hit
    exact (List.mem_append.mp hit).elim (List.mem_append_left _) (fun h => moveIncluded h)
  refine Replay.Program.embedTransition ?_ (fun _ hit => included hit)
  refine Binary.path.bind (GF := GF) (post := fun t => Resumed img b s u t r a word)
    (own := fun t => iprop(t.own cpu ∗ tailPages b real r a word))
    (xs := partialRows) (ys := moveRows ++ DirectMap.Loop.rows)
    (b := PTE.Write.exitPC) path ?_
  intro t resumed
  obtain ⟨z,call,after⟩ := testTail (rsw := rsw) cpu hc image p cov entry small rest resumed
  refine (call.frame (tailPages b real r a word)).consequence .rfl ?_
  iintro H
  iexists z
  iframe H
  ipureintro
  exact after

end M0.Runtime.Kspace.Table.Boot.Linear
