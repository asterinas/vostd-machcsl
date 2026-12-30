import M0.Runtime.Kspace.Table.Boot.Address
import M0.Runtime.Kspace.Table.DirectMap.PTE.Address
import M0.Runtime.Kspace.Table.DirectMap.PTE.Write
import M0.Runtime.Kspace.Table.Cursor.Pages

/-! The release fence precedes the first store into the permanent
linear map. Exactly one previously zero child changes. The remainder
of the pool, the root, and every other child are returned unchanged. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}
variable {word : PAddr}

def leafValue (word : PAddr) := PageEntry.value 0 (Leaf.byte word)
def leafPage (word : PAddr) := Write.updated (fun _ => 0) 0 (leafValue word)

theorem leafWord (word : PAddr) (i : Nat) :
    Enter.selected (leafPage word) i =
      if i = 0 then (if PageEntry.enabled (Leaf.byte word) then 0xe7 else 0x27) else 0 := by
  rw [leafPage,Write.selected,Enter.selectedZero]
  unfold leafValue PageEntry.value PageEntry.bits
  split <;> first | rfl | split <;> rfl

def storeRows := Address.rows ++ Write.rows
def installRows := (leafRows ++ PageEntry.rows) ++ storeRows

def Written (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word : PAddr) :=
  ∃ u, Encoded img b s u r a x word ∧ Address.Post u t (a+4096) 0

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

def mappedPage (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  iprop(block a 4096 (result b r a).page ∗ block (a+4096) 4096 (leafPage word) ∗
    Cursor.Pages.other real (result b r a).cache (a+4096))

include hc image p cov ram

theorem storeLeaf (h : Encoded img b s u r a x word) (yes : enough b = true)
    (small : Cursor.wide b.limit = false) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Item.returnPC
      iprop(u.own cpu ∗ remaining b real r a) storeRows Write.exitPC
      iprop(∃ t : State, ⌜Written img b s t r a x word⌝ ∗ t.own cpu ∗ mappedPage b real r a word) := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨t,path,out⟩ := Address.run cpu hc image access (h.destination p cov small)
  have before := h
  obtain ⟨_,⟨seen,_⟩,encoded⟩ := h
  obtain ⟨_,region,hit⟩ := seen.vacant p cov small
  have value : t.regs.get 10 = leafValue word := out.value.trans encoded.out
  have store := Write.run cpu hc access ram region (i := 0) (by decide)
    out.address value (fun _ => 0)
  have call := (path.frame _).append store
  have view := Cursor.Pages.expose (GF := GF) real hit
  rw [remaining,ite_eq_left yes]
  unfold mappedPage leafPage
  apply (call.frame iprop(block a 4096 (result b r a).page ∗
    Cursor.Pages.other real (result b r a).cache (a+4096))).consequence
  · iintro ⟨Hu,Hpage,Hpool⟩
    icases view.1 $$ Hpool with ⟨Hchild,Hrest⟩
    iframe Hu Hchild Hpage Hrest
  iintro ⟨⟨Ht,Hchild⟩,Hpage,Hrest⟩
  iexists t
  iframe Ht Hchild Hpage Hrest
  ipureintro
  exact ⟨u,before,out⟩

theorem installLeaf (h : Inspected img b s r a x) (yes : enough b = true)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (boundaryPC b)
      iprop(s.own cpu ∗ remaining b real r a) installRows Write.exitPC
      iprop(∃ t : State, ⌜Written img b s t r a x word⌝ ∗ t.own cpu ∗ mappedPage b real r a word) := by
  apply (encodeLeaf (rsw := rsw) cpu hc image p cov ram h yes small isa).bind
    (own := fun u : State => iprop(u.own cpu ∗ remaining b real r a))
  intro u enc
  exact storeLeaf (rsw := rsw) cpu hc image p cov ram enc yes small

end M0.Runtime.Kspace.Table.Boot
