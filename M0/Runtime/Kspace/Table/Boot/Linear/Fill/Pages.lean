import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Result

/-! During iteration only the leaf table is mutable. Frame out all
other pages. Expose both written tables for a mixed tail. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def owned (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  if b.limit.toNat % 2^30 = 0 then pages b real r a word
  else iprop(block (tailFrame b r a) 4096 (activeTable b r a word) ∗ restPages b real r a word)

theorem separate (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) :
    tailPages (GF := GF) b real r a word ⊢
      block (tailFrame b r a) 4096 (tailTable b word) ∗ others b real r a word := by
  unfold tailPages tailFrame others
  split
  · unfold mediumPages
    iintro ⟨⟨Hp,Hc⟩,Ho⟩
    iframe Hc Hp Ho
  unfold basePages
  iintro ⟨Hn,Hc,Ho⟩
  iframe Hc Hn Ho

/-- Pages below the 1 GiB table in the final address calculation. -/
def lowerTables
    (b : BootConfig) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  if b.limit.toNat % 2^30 = 0 then iprop(emp)
  else if 2^21 ≤ b.limit.toNat % 2^30 then
    if residue b = 0 then block (newPage b r a) 4096 (table b word (slots b))
    else iprop(block (newPage b r a) 4096 (linkedTable b r a word) ∗
      block (nestedPage b r a) 4096 (childPages b word (childSlots b)))
  else iprop(block (newPage b r a) 4096 (nestedTable b r a) ∗
    block (nestedPage b r a) 4096 (table b word (slots b)))

/-- Lend out exactly the page images used by the decoder and recover
the entire checkpoint when the caller returns them. -/
theorem views
    (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) :
    owned (GF := GF) b real r a word ⊢
      block a 4096 (result b r a).page ∗ block (a+4096) 4096 (finalTable b r a word) ∗
      lowerTables b r a word ∗
      (block a 4096 (result b r a).page -∗ block (a+4096) 4096 (finalTable b r a word) -∗
        lowerTables b r a word -∗ owned b real r a word) := by
  unfold owned finalTable lowerTables
  by_cases zero : b.limit.toNat % 2^30 = 0
  · simp only [ite_eq_left zero,pages]
    iintro ⟨Hr,Hp,Hrest⟩
    iframe Hr Hp
    isplitl []
    · iempintro
    iintro Hr Hp _
    iframe Hr Hp Hrest
  simp only [ite_eq_right zero,tailFrame,restPages,activeTable]
  by_cases done : residue b = 0
  case neg =>
    simp only [ite_eq_right done,ite_eq_left (medium done),withChild,nestedRest]
    iintro ⟨Hc,Hnew,Hp,Hr,Hrest⟩
    iframe Hr Hp Hc Hnew
    iintro Hr Hp ⟨Hc,Hnew⟩
    iframe Hr Hp Hc Hnew Hrest
  simp only [ite_eq_left done,others]
  split
  · unfold otherPages
    iintro ⟨Hc,Hp,Hr,Hrest⟩
    iframe Hr Hp Hc
    iintro Hr Hp Hc
    iframe Hr Hp Hc Hrest
  unfold nestedRest
  iintro ⟨Hn,Hc,Hp,Hr,Hrest⟩
  iframe Hr Hp Hc Hn
  iintro Hr Hp ⟨Hc,Hn⟩
  iframe Hr Hp Hc Hn Hrest

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
