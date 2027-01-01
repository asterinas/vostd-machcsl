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

/-- The direct-map tail consumes zero, one or two frames. -/
def unspent (b : BootConfig) (r : FreeRAM) (a : PAddr) : FreeRAM :=
  if b.limit.toNat % 2^30 = 0 then (result b r a).cache.pool
  else if residue b = 0 ∧ 2^21 ≤ b.limit.toNat % 2^30 then secondPool b r a
  else (secondPool b r a).takeRange (nestedPage b r a) 4096

def otherChildren (b : BootConfig) (r : FreeRAM) (a : PAddr) :=
  (result b r a).cache.used.erase (a+4096)

/-- Separate the root and the direct map from the unused kernel
children and the remaining pool. All three leaf sizes use this view. -/
theorem parts (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) :
    owned (GF := GF) b real r a word ⊣⊢
      block a 4096 (result b r a).page ∗ block (a+4096) 4096 (finalTable b r a word) ∗
      lowerTables b r a word ∗ real.pool (unspent b r a).free ∗
      Cached.children (otherChildren b r a) := by
  unfold owned finalTable lowerTables unspent otherChildren
  by_cases zero : b.limit.toNat % 2^30 = 0
  · simp only [ite_eq_left zero,pages,Cursor.Pages.other]
    constructor
    · iintro ⟨Hr,Hp,Hrest⟩
      iframe Hr Hp Hrest
    iintro ⟨Hr,Hp,_,Hrest⟩
    iframe Hr Hp Hrest
  simp only [ite_eq_right zero,tailFrame,restPages,activeTable]
  by_cases done : residue b = 0
  case neg =>
    simp only [ite_eq_left (medium done),done,_root_.false_and,ite_false,withChild,nestedRest]
    constructor
    · iintro ⟨Hc,Hnew,Hp,Hr,Hrest⟩
      iframe Hr Hp Hc Hnew Hrest
    iintro ⟨Hr,Hp,⟨Hc,Hnew⟩,Hrest⟩
    iframe Hr Hp Hc Hnew Hrest
  simp only [done,_root_.true_and,ite_true,others]
  split
  · unfold otherPages secondPool
    constructor
    · iintro ⟨Hc,Hp,Hr,Hrest⟩
      iframe Hr Hp Hc Hrest
    iintro ⟨Hr,Hp,Hc,Hrest⟩
    iframe Hr Hp Hc Hrest
  unfold nestedRest
  constructor
  · iintro ⟨Hn,Hc,Hp,Hr,Hrest⟩
    iframe Hr Hp Hc Hn Hrest
  iintro ⟨Hr,Hp,⟨Hc,Hn⟩,Hrest⟩
  iframe Hr Hp Hc Hn Hrest

/-- Lend out exactly the page images used by the decoder and recover
the entire checkpoint when the caller returns them. -/
theorem views
    (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) :
    owned (GF := GF) b real r a word ⊢
      block a 4096 (result b r a).page ∗ block (a+4096) 4096 (finalTable b r a word) ∗
      lowerTables b r a word ∗
      (block a 4096 (result b r a).page -∗ block (a+4096) 4096 (finalTable b r a word) -∗
        lowerTables b r a word -∗ owned b real r a word) := by
  have h := parts (GF := GF) b real r a word
  apply h.1.trans
  iintro ⟨Hr,Hp,Hl,Hrest⟩
  iframe Hr Hp Hl
  iintro Hr Hp Hl
  iapply h.2
  iframe Hr Hp Hl Hrest

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
