import M0.Runtime.Kspace.Table.Boot.Linear.Follow
import M0.Runtime.Kspace.Table.Boot.Linear.Lookup

/-! Read the root and the active table, before and after publication, at the indices
of an arbitrary address in the installed prefix. This is the address
calculation for those bytes, before the new root is activated. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {b : BootConfig} {s t u v : State} {a word : PAddr} {i j : Nat}

open LeanRV64D.Functions (PPN_of_PTE)
variable {img : Image} {r : FreeRAM} {x : BitVec 32}

theorem Reached.root (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false) :
    Cursor.Find.Lookup b.ram a (a+4096) (result b r a).page := by
  obtain ⟨_,⟨⟨_,firstCall⟩,_⟩,_⟩ := h.trace
  obtain ⟨_,_,_,map,_⟩ := firstCall.install small
  obtain ⟨_,⟨_,_,⟨_,_,⟨_,done,_⟩,_,_,_⟩,_⟩,_⟩ := map
  exact done.lookup

def Resolves (page : Bytes) (b : BootConfig) (r : FreeRAM) (a word pa : PAddr) : Prop :=
  let va := direct pa
  let vpn := PagingMode.sv48.vpnOf va
  let root := entryAt (result b r a).page va 3
  let pte := entryAt page va 2
  PagingMode.sv48.canonical va ∧ vpnIdx vpn 3 = 256 ∧
    root &&& 1 = 1 ∧ root &&& 14 = 0 ∧
    ((root <<< 2) &&& Borrow.Setup.ppnMask) = a+4096 ∧
    (vpnIdx vpn 2).toNat = pa.toNat / 2^30 ∧
    pageAligned 2 (PPN_of_PTE pte) ∧
    paOf (pagePpn 2 (PPN_of_PTE pte) vpn) va = pa ∧
    pte &&& 1023 = if PageEntry.enabled (Leaf.byte word) then 0xe7 else 0x27

theorem Reached.addressIn (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false)
    (page : Bytes) (agree : ∀ j < count b,
      Table.Enter.selected page j = Table.Enter.selected (table word (count b)) j)
    {pa : PAddr} (covered : pa.toNat < count b * 2^30) :
    Resolves page b r a word pa := by
  have root := h.root small
  have hi : pa.toNat / 2^30 < count b := by omega
  obtain ⟨decoded,flags⟩ := leaf word small hi
  rw [← agree _ hi] at decoded flags
  obtain ⟨canon,top,idx,align,addr⟩ := lookup page small covered decoded
  refine ⟨canon,top,?_,?_,?_,idx,align,addr,?_⟩
  · rw [entryAt,top]; exact root.valid
  · rw [entryAt,top]; exact root.nonleaf
  · rw [entryAt,top]; exact root.decoded
  rw [entryAt,idx]
  exact flags

theorem Reached.address (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (covered : pa.toNat < count b * 2^30) :
    Resolves (table word (count b)) b r a word pa :=
  h.addressIn small _ (fun _ _ => rfl) covered

def finalTable (b : BootConfig) (r : FreeRAM) (a word : PAddr) : Bytes :=
  if b.limit.toNat % 2^30 = 0 then table word (count b) else extended b r a word

/-- The two tables used by the decoder are the ones owned at the
new checkpoint. The caller can lend them out and recover all pages. -/
theorem finalViews [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) :
    finalPages (GF := GF) b real r a word ⊢
      block a 4096 (result b r a).page ∗ block (a+4096) 4096 (finalTable b r a word) ∗
      (block a 4096 (result b r a).page -∗ block (a+4096) 4096 (finalTable b r a word) -∗
        finalPages b real r a word) := by
  unfold finalPages finalTable
  by_cases zero : b.limit.toNat % 2^30 = 0
  · simp only [ite_eq_left zero,pages]
    iintro ⟨Hr,Hp,Hrest⟩
    iframe Hr Hp
    iintro Hr Hp
    iframe Hr Hp Hrest
  simp only [ite_eq_right zero,expandedPages,pair,otherPages]
  iintro ⟨⟨Hp,Hc⟩,Hr,Hrest⟩
  iframe Hr Hp
  iintro Hr Hp
  iframe Hr Hp Hc Hrest

theorem Advanced.address (h : Advanced img b s t r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (covered : pa.toNat < count b * 2^30) :
    Resolves (finalTable b r a word) b r a word pa := by
  obtain ⟨_,entry,_⟩ := h.trace
  refine entry.addressIn small _ ?_ covered
  intro j lt
  unfold finalTable
  split
  · rfl
  rw [extendedSlot,ite_eq_right (Nat.ne_of_lt lt),slot]

end M0.Runtime.Kspace.Table.Boot.Linear
