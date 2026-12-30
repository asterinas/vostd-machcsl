import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ChildLink

/-! The parent receives an indirect PTE. Follow that pointer into
the newly cleared child and install all remaining base-page leaves. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)

def restPages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  if residue b = 0 then others b real r a word else withChild b real r a word (childPages b word (childSlots b))

include hc image p cov ram

theorem descend (state : Ready img b s r a word (slots b))
    (h : Prepared img b s t r a word) (more : residue b ≠ 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.reprReturn
      iprop(t.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b)) ∗
        withChild b real r a word (fun _ => 0)) continuedRows Loop.finishedPC
      iprop(∃ q : State, ⌜ChildComplete img b s q r a word⌝ ∗ q.own cpu ∗
        block (tailFrame b r a) 4096 (linkedTable b r a word) ∗ withChild b real r a word (childPages b word (childSlots b))) := by
  have write := publish (rsw := rsw) cpu hc image p cov ram h
  rw [tailFrame,ite_eq_left (medium more)]
  have run := write.bindFrame
    (own := fun z : State => iprop(z.own cpu ∗ block (newPage b r a) 4096 (linkedTable b r a word)))
    (ys := continuedRows) (d := Loop.finishedPC)
    (R := iprop(∃ q : State, ⌜ChildComplete img b s q r a word⌝ ∗ q.own cpu ∗
      block (newPage b r a) 4096 (linkedTable b r a word) ∗ withChild b real r a word (childPages b word (childSlots b))))
    (withChild b real r a word (fun _ => 0)) (by
      intro z pub
      have leaf := childAll (rsw := rsw) cpu hc image p cov ram state pub more
      unfold withChild
      apply (leaf.frame iprop(block (newPage b r a) 4096 (linkedTable b r a word) ∗
        nestedRest b real r a word)).consequence
      · iintro ⟨⟨Hz,Hp⟩,Hc,Ho⟩
        iframe Hz Hc Hp Ho
      iintro ⟨⟨%q,%written,Hq,Hc⟩,Hp,Ho⟩
      iexists q
      iframe Hq Hp Hc Ho
      ipureintro
      exact written)
  apply Replay.Program.embedTransition _ (fun _ hit =>
    (List.mem_append.mp hit).elim (fun h => publishIncluded h) id)
  apply run.consequence _ .rfl
  iintro ⟨Ht,Hp,Ho⟩
  iframe Ht Hp Ho

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
