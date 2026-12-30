import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Take

/-! After the last complete 2 MiB leaf, claim and clear the next cached
frame. The insertion index and occupancy are the number of leaves already
installed in the parent. Its contents are still unchanged at reprReturn. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

open AllocEntry.Success (Packed)

theorem medium (more : residue b ≠ 0) : 2^21 ≤ b.limit.toNat % 2^30 := by
  unfold residue at more
  split at more
  · assumption
  contradiction

structure Prepared (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  trace : ∃ v, Taken img b s v r a word ∧ Packed b v t (nestedPage b r a) callDepth 2
  input : AllocEntry.Install.InputAt b t (newPage b r a) entrySP secondRef (slots b)
    (nestedPointer b r a) (BitVec.ofNat 16 (slots b))

theorem Taken.prepare (h : Taken img b s v r a word) (p : Plan b) (more : residue b ≠ 0)
    (packed : Packed b v t (nestedPage b r a) callDepth 2) : Prepared img b s t r a word := by
  obtain ⟨w,deep,live,hit⟩ := h.trace
  obtain ⟨_,_,_,_,diff,served⟩ := hit.pick
  have region := live.cursor.region
  have frame := live.state.frame
  have old := live.state.count
  rw [tailFrame,ite_eq_left (medium more)] at region frame old
  have keep := callbackKeep p served packed frame diff
  have count := keep.keep old (.inr (.inl ⟨Nat.le_refl _,by omega⟩))
  exact ⟨⟨v,h,packed⟩,callbackInput served packed keep frame region count deep.indirect.desc
    deep.fields.2.2.2 deep.space (bound b) (by decide +kernel) (by decide +kernel)⟩

theorem encodeIncluded : encodeRows ⊆ continuedRows := by
  intro row hit
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (reattachIncluded (List.mem_append_left _ hit))))

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def others (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  if 2^21 ≤ b.limit.toNat % 2^30 then
    iprop(block (a+4096) 4096 (extended b r a word) ∗ otherPages b real r a)
  else iprop(block (newPage b r a) 4096 (nestedTable b r a) ∗ nestedRest b real r a word)

def cleared (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  iprop(block (nestedPage b r a) 4096 (fun _ => 0) ∗ nestedRest b real r a word)

def restPages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  if residue b = 0 then others b real r a word else cleared b real r a word

variable [BootWindow] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem claim (h : Taken img b s v r a word) (more : residue b ≠ 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg AllocEntry.allocReturn
      iprop(v.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b)) ∗ others b real r a word)
      encodeRows AllocEntry.reprReturn
      iprop(∃ t : State, ⌜Prepared img b s t r a word⌝ ∗ t.own cpu ∗
        block (tailFrame b r a) 4096 (table b word (slots b)) ∗ cleared b real r a word) := by
  obtain ⟨_,_,_,hit⟩ := h.trace
  obtain ⟨_,_,_,fresh,_,served⟩ := hit.pick
  let g := fun j => real.byte ((nestedPage b r a).toNat + j)
  let parent := block (GF := GF) (tailFrame b r a) 4096 (table b word (slots b))
  have take := fresh.take (GF := GF) ram real
  have split : iprop(parent ∗ others b real r a word) ⊢
      block (nestedPage b r a) 4096 g ∗ parent ∗ nestedRest b real r a word := by
    rw [others,ite_eq_left (medium more)]
    unfold otherPages nestedRest secondPool g
    unfold secondPool at take
    iintro ⟨Hleaf,Hp,Hr,Hpool,Hu⟩
    icases take $$ Hpool with ⟨Hchild,Hpool⟩
    iframe Hchild Hleaf Hp Hr Hpool Hu
  have path := callbackEncode (rsw := rsw) cpu hc image p cov ram served.input fresh.2.1 g split
  apply path.consequence .rfl
  unfold cleared
  iintro ⟨%t,%packed,Ht,Hchild,Hleaf,Hrest⟩
  iexists t
  iframe Ht Hleaf Hchild Hrest
  ipureintro
  exact h.prepare p more packed

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
