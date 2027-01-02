import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Decode
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Descend

/-! Reach the cursor destructor on every nonempty tail, including
the final descent into a freshly allocated base-page table. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

theorem noMore (base : Cursor.Range b.limit) : left b (slots b) = 0 ↔ residue b = 0 := by
  rw [← (endFacts base).1]
  exact ⟨fun eq => by rw [eq]; rfl,fun eq => BitVec.eq_of_toNat_eq eq⟩

structure Exit (img : Image) (b : BootConfig) (t : State) (r : FreeRAM) (a word : PAddr) : Prop where
  trace : ∃ z, Ready img b z r a word (slots b) ∧
    if residue b = 0 then t = z else ChildComplete img b z t r a word

theorem Exit.limit (h : Exit img b t r a word) (base : Cursor.Range b.limit) :
    t.regs.get 10 = b.limit := by
  obtain ⟨z,state,out⟩ := h.trace
  split at out
  · rename_i done
    subst t
    obtain ⟨_,test⟩ := state.test
    exact (finishedFields test (range base (Nat.le_refl _)) ((noMore base).mpr done)).2
  exact out.limit

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem close (elf : Kspace.Next.ImageOK img) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (h : Ready img b t r a word (slots b))
    {bounds : PAddr × PAddr × PAddr} (saved : savedBounds t = bounds) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (stop b)
      iprop(t.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b)) ∗ others b real r a word) continuedRows Loop.finishedPC
      iprop(∃ z : State, ⌜Exit img b z r a word ∧ savedBounds z = bounds⌝ ∗
        z.own cpu ∗ block (tailFrame b r a) 4096 (activeTable b r a word) ∗ restPages b real r a word) := by
  have endEq := noMore (Cursor.Range.ofPlan p cov)
  by_cases done : residue b = 0
  · have path := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
      cpu cfg (stop b) iprop(t.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b)) ∗ others b real r a word)
    rw [restPages,ite_eq_left done,activeTable,ite_eq_left done,show Loop.finishedPC = stop b by simp only [stop,Loop.targetPC,endEq.mpr done,↓reduceIte]]
    refine Replay.Program.embedTransition ?_ (List.nil_subset _)
    apply path.consequence .rfl
    iintro H
    iexists t
    iframe H
    ipureintro
    exact ⟨⟨t,h,by rw [ite_eq_left done]⟩,saved⟩
  obtain ⟨z,path,taken⟩ := take (rsw := rsw) cpu hc image p cov ram elf entry small h
    (mt endEq.mp done)
  rw [restPages,ite_eq_right done]
  have prepare := claim (rsw := rsw) (real := real) cpu hc image p cov ram taken done
  have framed := path.frame (others b real r a word)
  have join := (framed.consequence (show iprop(t.own cpu ∗ block (tailFrame b r a) 4096
      (table b word (slots b)) ∗ others b real r a word) ⊢ _ from by
    iintro ⟨Ht,Hc,Ho⟩
    iframe Ht Hc Ho) (show _ ⊢ iprop(z.own cpu ∗ block (tailFrame b r a) 4096
      (table b word (slots b)) ∗ others b real r a word) from by
      iintro ⟨⟨Hz,Hc⟩,Ho⟩
      iframe Hz Hc Ho)).append prepare
  rw [activeTable,ite_eq_right done]
  have full := join.bind
    (own := fun y : State => iprop(y.own cpu ∗ block (tailFrame b r a) 4096
      (table b word (slots b)) ∗ withChild b real r a word (fun _ => 0)))
    (fun _ prepared => descend cpu hc image p cov ram h prepared done)
  have inc : (takeRows ++ encodeRows) ++ continuedRows ⊆ continuedRows := by
    intro row hit
    rcases List.mem_append.mp hit with first | after
    · exact (List.mem_append.mp first).elim (fun h => takeIncluded h) (fun h => encodeIncluded h)
    exact after
  apply Replay.Program.embedTransition _ (fun _ hit => inc hit)
  apply full.consequence .rfl
  iintro ⟨%q,%written,H⟩
  iexists q
  iframe H
  ipureintro
  exact ⟨⟨t,h,by rw [ite_eq_right done]; exact written⟩,written.saved.trans saved⟩

theorem fill (elf : Kspace.Next.ImageOK img) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (out : Continued img b s u t r a x word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Loop.targetPC (tailLeft b))
      iprop(t.own cpu ∗ block (tailFrame b r a) 4096 (tailTable b word) ∗ others b real r a word) continuedRows Loop.finishedPC
      iprop(∃ z : State, ⌜Exit img b z r a word ∧ savedBounds z = savedBounds t⌝ ∗
        z.own cpu ∗ block (tailFrame b r a) 4096 (activeTable b r a word) ∗ restPages b real r a word) := by
  have path := run (rsw := rsw) cpu hc image p cov ram small (start entry p small out)
    (positive out.range.bounds rest)
  simp only [pc,(first b).2.1,(first b).2.2] at path
  have loop : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Loop.targetPC (tailLeft b))
      iprop(t.own cpu ∗ block (tailFrame b r a) 4096 (tailTable b word) ∗ others b real r a word)
      continuedRows (stop b)
      iprop(∃ z : State, ⌜Ready img b z r a word (slots b) ∧ savedBounds z = savedBounds t⌝ ∗ z.own cpu ∗
        block (tailFrame b r a) 4096 (table b word (slots b)) ∗ others b real r a word) := by
    apply (path.frame (others b real r a word)).consequence
    · iintro ⟨Ht,Hc,Ho⟩
      iframe Ht Hc Ho
    iintro ⟨⟨%z,%ready,Hz,Hc⟩,Ho⟩
    iexists z
    iframe Hz Hc Ho
    ipureintro
    exact ready
  have full := loop.bind
    (own := fun z : State => iprop(z.own cpu ∗ block (tailFrame b r a) 4096
      (table b word (slots b)) ∗ others b real r a word))
    (fun z h => close cpu hc image p cov ram elf entry small h.1 h.2)
  exact Replay.Program.embedTransition full fun _ hit => (List.mem_append.mp hit).elim id id

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
