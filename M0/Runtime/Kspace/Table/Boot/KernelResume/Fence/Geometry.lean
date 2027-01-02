import M0.Runtime.Kspace.Table.Boot.KernelResume.Fence.Link
import M0.Runtime.Kspace.Table.Boot.KernelStart.Switch

/-! Derive the addresses and exact pointer encodings needed by the
hardware PTW from the four pages built by the image mapper. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelStart
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill DescriptorMap KernelResume

set_option maxHeartbeats 3100000
set_option maxRecDepth 65536

variable {b : BootConfig} {s u : State} {img : Image} {r : FreeRAM}
    {a word parent : PAddr} {x : BitVec 32}

def tableFrame (b : BootConfig) (r : FreeRAM) (a : PAddr) : Nat → PAddr
  | 0 => KernelMap.leaf (leftover b r a)
  | 1 => Attach.fresh (leftover b r a)
  | 2 => kernelPage b r a
  | _ => a

def permanent (b : BootConfig) (r : FreeRAM) (a : PAddr) : OwnedPath where
  base i := Tree.ppn (tableFrame b r a i)
  frac _ := .own 1

def tableData (b : BootConfig) (r : FreeRAM) (a word : PAddr) : Nat → Bytes
  | 0 => contents (leftover b r a) word
  | 1 => KernelMap.middlePage (leftover b r a)
  | 2 => KernelMap.parentPage (leftover b r a)
  | _ => (result b r a).page

structure Frames (b : BootConfig) (r : FreeRAM) (a : PAddr) : Prop where
  frame : ∀ i ≤ 3, Slot.Frame b (tableFrame b r a i)
  mapped : ∀ i ≤ 3, Memset.Region b.ram (tableFrame b r a i) 4096
  root : Enter.selected (result b r a).page 511 = kPtr (Tree.ppn (kernelPage b r a))

theorem Completed.frames (h : Completed img b s u r a x word parent)
    (yes : prepared b = true) (small : Cursor.wide b.limit = false) : Frames b r a := by
  obtain ⟨_,out,_⟩ := h.active yes
  obtain ⟨_,_,ready,built⟩ := out.constructed yes
  obtain ⟨_,locked,_⟩ := built.trace
  obtain ⟨_,_,_,one,two⟩ := locked.trace
  obtain ⟨root,top,middle⟩ := out.pointers yes small
  constructor
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact two.held.frame
    · exact one.held.frame
    · exact ready.idle.frame
    exact ready.layout.rootFrame
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
    · exact locked.rest.mapped
    · exact middle.mapped
    · exact top.mapped
    exact root.mapped
  obtain ⟨_,desc⟩ := out.descriptorResult
  obtain ⟨_,first,_⟩ := desc.trace
  obtain ⟨_,mapping,_⟩ := first.trace
  obtain ⟨_,before,_⟩ := mapping.probe
  obtain ⟨_,selected,_⟩ := before.trace
  obtain ⟨_,_,init,_⟩ := selected.trace
  obtain ⟨page,_,_⟩ := init.rootPage small
  have pos : kernelPage b r a = page.child 255 := by
    exact KernelSlot.address (page.lookup 255)
  rw [pos]
  exact page.high 255

theorem Frames.address (h : Frames b r a) (i : Nat) (hi : i ≤ 3)
    (vpn : BitVec PagingMode.sv48.vpnBits) :
    (permanent b r a).addr vpn i = wordAt (tableFrame b r a i) (vpnIdx vpn i).toNat := by
  let f := tableFrame b r a i
  let j := vpnIdx vpn i
  have upper : f.toNat + 4096 ≤ 2^39 := (h.mapped i hi).mapped
  have aligned : f.toNat % 4096 = 0 := (h.frame i hi).aligned
  have low := j.isLt
  apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 64 (Tree.ppn f ++ (j ++ 0#3))).toNat = (wordAt f j.toNat).toNat
  rw [BitVec.toNat_setWidth,BitVec.toNat_append_eq_mul_add,BitVec.toNat_append_eq_mul_add,
    Tree.ppn,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show (0#3).toNat = 0 from rfl,wordAt,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Frames.valid [Board] (h : Frames b r a) (ram : b.ram.Within machine.ram)
    (vpn : BitVec PagingMode.sv48.vpnBits) : (permanent b r a).valid vpn 3 := by
  intro i hi
  rw [h.address i hi vpn]
  let j := vpnIdx vpn i
  have size := j.isLt
  have avail := h.mapped i hi
  have high : (tableFrame b r a i).toNat + 4096 ≤ 2^39 := avail.mapped
  have aligned := avail.aligned
  have bounds := avail.inside
  unfold RamBank.contains at bounds
  refine ⟨ram.contains ?_,?_⟩
  · unfold RamBank.contains
    rw [wordAt,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [wordAt,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Frames.pointer (h : Frames b r a) (i : Nat) (hi : i < 3) :
    Enter.selected (tableData b r a word (i+1)) (vpnIdx Fence.vpn (i+1)).toNat =
      kPtr (Tree.ppn (tableFrame b r a i)) := by
  have fits := Encode.Fits.mapped (h.mapped i (by omega)).mapped (h.frame i (by omega)).aligned
  rw [Tree.ppn,← fits.pointer]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · change Enter.selected (Allocate.installed 1 _) 1 = _
    rw [Allocate.installed,AllocEntry.Install.updated,← DirectMap.PTE.Write.updated,
      DirectMap.PTE.Write.selected,ite_eq_left rfl]
    rfl
  · change Enter.selected (Allocate.installed 510 _) 510 = _
    rw [Allocate.installed,AllocEntry.Install.updated,← DirectMap.PTE.Write.updated,
      DirectMap.PTE.Write.selected,ite_eq_left rfl]
    rfl
  exact h.root.trans fits.pointer.symm

theorem imageWord (inv : Cached.Inventory) (word : PAddr)
    (vpn : BitVec PagingMode.sv48.vpnBits) (ppn : BitVec 44)
    (inside : (vpnIdx vpn 0).toNat < 144)
    (encoded : Encode.pageBits ((KernelMap.batch inv word).target (vpnIdx vpn 0).toNat) =
      mkPte ppn 0) :
    Enter.selected (contents inv word) (vpnIdx vpn 0).toNat =
      BootFetch.word ppn (Tree.ad word) (Tree.ad word) := by
  rw [entryValue,ite_eq_left inside,PageEntry.value,encoded,BootFetch.canonical]
  unfold Tree.ad
  have flags (bits : BitVec 8) : mkPte ppn 0 ||| bits.setWidth 64 = mkPte ppn bits := by
    apply BitVec.eq_of_toNat_eq
    rw [mkPte,mkPte,BitVec.toNat_or,BitVec.toNat_append,BitVec.toNat_append,
      BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show bits.toNat < 2^64 by have b := bits.isLt; omega)]
    simp only [BitVec.toNat_append,show (0 : BitVec 8).toNat = 0 from rfl,Nat.or_zero]
  cases PageEntry.enabled (Borrow.Leaf.byte word)
  · exact flags 0x2f
  exact flags 0xef

end M0.Runtime.Kspace.Table.Boot.KernelStart
