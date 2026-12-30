import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Claim

/-! Finish at the destructor when there is no remaining work. For
a mixed tail, claim the child and return from encoding its PTE
with the parent ready for insertion. Both paths keep the filled page. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

def tailPC (b : BootConfig) := if residue b = 0 then Loop.finishedPC else AllocEntry.reprReturn

theorem noMore (base : Cursor.Range b.limit) : left b (slots b) = 0 ↔ residue b = 0 := by
  rw [← (endFacts base).1]
  exact ⟨fun eq => by rw [eq]; rfl,fun eq => BitVec.eq_of_toNat_eq eq⟩

structure Exit (img : Image) (b : BootConfig) (t : State) (r : FreeRAM) (a word : PAddr) : Prop where
  trace : ∃ z, Ready img b z r a word (slots b) ∧
    if residue b = 0 then t = z else Prepared img b z t r a word

theorem Exit.complete (h : Exit img b t r a word) (base : Cursor.Range b.limit)
    (done : residue b = 0) :
    tailPC b = Loop.finishedPC ∧ t.regs.get 10 = b.limit ∧
      Ready img b t r a word (slots b) := by
  obtain ⟨z,state,eq⟩ := h.trace
  rw [ite_eq_left done] at eq
  subst t
  obtain ⟨v,out⟩ := state.test
  have f := finishedFields out (range base (Nat.le_refl _)) ((noMore base).mpr done)
  exact ⟨ite_eq_left done,f.2,state⟩

theorem Exit.mixed (h : Exit img b t r a word) (more : residue b ≠ 0) :
    tailPC b = AllocEntry.reprReturn ∧
      ∃ z, Ready img b z r a word (slots b) ∧ Prepared img b z t r a word := by
  obtain ⟨z,state,after⟩ := h.trace
  rw [ite_eq_right more] at after
  exact ⟨ite_eq_right more,z,state,after⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem close (elf : Kspace.Next.ImageOK img) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (h : Ready img b t r a word (slots b)) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (stop b)
      iprop(t.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b)) ∗ others b real r a word) continuedRows (tailPC b)
      iprop(∃ z : State, ⌜Exit img b z r a word⌝ ∗
        z.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b)) ∗ restPages b real r a word) := by
  have endEq := noMore (Cursor.Range.ofPlan p cov)
  by_cases done : residue b = 0
  · have path := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
      cpu cfg (stop b) iprop(t.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b)) ∗ others b real r a word)
    rw [restPages,ite_eq_left done,show tailPC b = stop b by simp only [tailPC,stop,Loop.targetPC,(endEq.mpr done),done,↓reduceIte]]
    refine Replay.Program.embedTransition ?_ (List.nil_subset _)
    apply path.consequence .rfl
    iintro H
    iexists t
    iframe H
    ipureintro
    exact ⟨t,h,by rw [ite_eq_left done]⟩
  obtain ⟨z,path,taken⟩ := take (rsw := rsw) cpu hc image p cov ram elf entry small h
    (mt endEq.mp done)
  rw [tailPC,ite_eq_right done,restPages,ite_eq_right done]
  have prepare := claim (rsw := rsw) (real := real) cpu hc image p cov ram taken done
  have framed := path.frame (others b real r a word)
  have join := (framed.consequence (show iprop(t.own cpu ∗ block (tailFrame b r a) 4096
      (table b word (slots b)) ∗ others b real r a word) ⊢ _ from by
    iintro ⟨Ht,Hc,Ho⟩
    iframe Ht Hc Ho) (show _ ⊢ iprop(z.own cpu ∗ block (tailFrame b r a) 4096
      (table b word (slots b)) ∗ others b real r a word) from by
      iintro ⟨⟨Hz,Hc⟩,Ho⟩
      iframe Hz Hc Ho)).append prepare
  apply Replay.Program.embedTransition _ (fun _ hit =>
    (List.mem_append.mp hit).elim (fun h => takeIncluded h) (fun h => encodeIncluded h))
  apply join.consequence .rfl
  iintro ⟨%y,%prepared,H⟩
  iexists y
  iframe H
  ipureintro
  exact ⟨t,h,by rw [ite_eq_right done]; exact prepared⟩

theorem fill (elf : Kspace.Next.ImageOK img) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (out : Continued img b s u t r a x word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Loop.targetPC (tailLeft b))
      iprop(t.own cpu ∗ block (tailFrame b r a) 4096 (tailTable b word) ∗ others b real r a word) continuedRows (tailPC b)
      iprop(∃ z : State, ⌜Exit img b z r a word⌝ ∗
        z.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b)) ∗ restPages b real r a word) := by
  have path := run (rsw := rsw) cpu hc image p cov ram small (start entry p small out)
    (positive out.range.bounds rest)
  simp only [pc,(first b).2.1,(first b).2.2] at path
  have loop : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (Loop.targetPC (tailLeft b))
      iprop(t.own cpu ∗ block (tailFrame b r a) 4096 (tailTable b word) ∗ others b real r a word)
      continuedRows (stop b)
      iprop(∃ z : State, ⌜Ready img b z r a word (slots b)⌝ ∗ z.own cpu ∗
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
    (fun z h => close cpu hc image p cov ram elf entry small h)
  exact Replay.Program.embedTransition full fun _ hit => (List.mem_append.mp hit).elim id id

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
