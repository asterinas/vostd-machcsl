import M0.Runtime.Kspace.Table.Boot.Linear.Boundary
import M0.Runtime.Kspace.Table.Boot.Linear.Lookup

/-! Read the two concrete pages owned by Linear.pages at the indices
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

theorem Reached.address (h : Reached img b s t r a x word) (small : Cursor.wide b.limit = false)
    {pa : PAddr} (covered : pa.toNat < count b * 2^30) :
    let va := direct pa
    let vpn := PagingMode.sv48.vpnOf va
    let root := entryAt (result b r a).page va 3
    let pte := entryAt (table word (count b)) va 2
    PagingMode.sv48.canonical va ∧ vpnIdx vpn 3 = 256 ∧
      root &&& 1 = 1 ∧ root &&& 14 = 0 ∧
      ((root <<< 2) &&& Borrow.Setup.ppnMask) = a+4096 ∧
      (vpnIdx vpn 2).toNat = pa.toNat / 2^30 ∧
      pageAligned 2 (PPN_of_PTE pte) ∧
      paOf (pagePpn 2 (PPN_of_PTE pte) vpn) va = pa ∧
      pte &&& 1023 = if PageEntry.enabled (Leaf.byte word) then 0xe7 else 0x27 := by
  have root := h.root small
  have hi : pa.toNat / 2^30 < count b := by omega
  obtain ⟨decoded,flags⟩ := leaf word small hi
  obtain ⟨canon,top,idx,align,addr⟩ := lookup (table word (count b)) small covered decoded
  refine ⟨canon,top,?_,?_,?_,idx,align,addr,?_⟩
  · rw [entryAt,top]; exact root.valid
  · rw [entryAt,top]; exact root.nonleaf
  · rw [entryAt,top]; exact root.decoded
  rw [entryAt,idx]
  exact flags

end M0.Runtime.Kspace.Table.Boot.Linear
