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
  simp only [Bool.false_eq_true,ite_false]
  cases PageEntry.enabled (Leaf.byte word) <;> rfl

def installRows := (leafRows ++ PageEntry.rows) ++ storeRows

def Written (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) (word : PAddr) :=
  ∃ u, Encoded img b s u r a x word ∧ Address.Post u t (a+4096) 0

theorem Written.ofInstall (h : Inspected img b s r a x)
    (small : Cursor.wide b.limit = false) (post : Install.Post b s t (a+4096) 0 word 0 0) :
    Written img b s t r a x word := by
  obtain ⟨u,⟨v,prep,done⟩,addr⟩ := post
  have rest : Install.Prepared b s v (a+4096) 0 (DirectMap.Check.idx b.limit) 0 := by
    simpa only [DirectMap.Check.idx,small,Bool.false_eq_true,↓reduceIte] using prep
  exact ⟨u,⟨v,⟨h,rest⟩,done⟩,addr⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

def mappedPage (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  iprop(block a 4096 (result b r a).page ∗ block (a+4096) 4096 (leafPage word) ∗
    Cursor.Pages.other real (result b r a).cache (a+4096))

include hc image p cov ram

theorem installLeaf (h : Inspected img b s r a x) (yes : enough b = true)
    (small : Cursor.wide b.limit = false) (isa : DirectMap.PTE.Encode.ISA s.mem word b.harts) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (boundaryPC b)
      iprop(s.own cpu ∗ remaining b real r a) installRows Write.exitPC
      iprop(∃ t : State, ⌜Written img b s t r a x word⌝ ∗ t.own cpu ∗ mappedPage b real r a word) := by
  obtain ⟨_,_,hit⟩ := h.vacant p cov small
  have view := Cursor.Pages.expose (GF := GF) real hit
  rw [remaining,ite_eq_left yes,boundaryPC,DirectMap.Branch.target,small]
  change Binary.path _ _ _ _ KA.replaceEntry _ _ _ _
  unfold mappedPage installRows
  intro img' ok
  unfold Binary.resumeAt State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨⟨Hr,Hm⟩,Hpage,Hpool⟩,HΦ⟩
  ihave %count := h.count (GF := GF) p cov small $$ Hm
  icases view.1 $$ Hpool with ⟨Hchild,Hrest⟩
  have call := Install.run (rsw := rsw) cpu hc image p cov ram
    (h.install p cov small isa count) img' ok
  unfold Binary.resumeAt State.own Install.page Install.rows at call
  iapply call
  iframe Hw Hc Hclk Hp HT Hr Hm Hchild
  iintro Hc Hclk Hp HT ⟨%t,%post,Ht,Hchild⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists t
  unfold leafPage leafValue
  iframe Ht Hchild Hpage Hrest
  ipureintro
  exact Written.ofInstall h small post

end M0.Runtime.Kspace.Table.Boot
