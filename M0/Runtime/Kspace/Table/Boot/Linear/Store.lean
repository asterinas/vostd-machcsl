import M0.Runtime.Kspace.Table.Boot.Linear.Publish
import M0.Runtime.Kspace.Table.AllocEntry.Install.Link

/-! The next slot of the active table receives a non-leaf pointer.
The new child remains a separate zero block. The previous leaves
and every slot beyond the inserted pointer retain their bytes. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open DirectMap
open AllocEntry.Success (Packed)

variable {b : BootConfig} {s t u v : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def extended (b : BootConfig) (r : FreeRAM) (a word : PAddr) : Bytes :=
  AllocEntry.Install.updated (table word (count b)) (count b) (pointer b r a)

theorem extendedSlot (b : BootConfig) (r : FreeRAM) (a word : PAddr) (j : Nat) :
    Table.Enter.selected (extended b r a word) j =
      if j = count b then pointer b r a else
      if j < count b then PageEntry.value (offset j) (Leaf.byte word) else 0 := by
  rw [← slot]
  exact PTE.Write.selected (table word (count b)) (count b) j (pointer b r a)

structure Stored (img : Image) (b : BootConfig) (s u z : State) (r : FreeRAM)
    (a word : PAddr) : Prop where
  trace : ∃ v, Encoded img b s u v r a word ∧
    AllocEntry.Install.PostAt b v z (a+4096) entrySP (parentRef b) (pointer b r a)
      (BitVec.ofNat 16 (count b))

theorem Stored.linked (h : Stored img b s u t r a word) :
    ((Table.Enter.selected (extended b r a word) (count b) <<< 2) &&& Borrow.Setup.ppnMask) =
      newPage b r a ∧
    Report.Word t.mem (Slot.pa b (a+4096) 0) 2 (BitVec.ofNat 16 (count b + 1)) ∧
    Report.Word t.mem (physical (entrySP+8)) 8 (pointer b r a) := by
  obtain ⟨_,⟨_,ret,_⟩,out⟩ := h.trace
  obtain ⟨_,_,_,_,_,fresh,served⟩ := ret.pick
  rw [extendedSlot,ite_eq_left rfl,BitVec.ofNat_add]
  exact ⟨(Encode.Fits.mapped fresh.2.1.mapped served.input.frame.aligned).decode,out.count,out.copy⟩

def storeRows := claimRows ++ AllocEntry.installRows

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

def expandedPages (b : BootConfig) (real : BootImage) (r : FreeRAM) (a word : PAddr) : IProp GF :=
  iprop(pair b r a (extended b r a word) ∗ otherPages b real r a)

omit hc image p cov ram [BootWindow] in
private theorem frameStore {P Q R S T : IProp GF} {φ : State → Prop} {w : State}
    (store : Binary.path phys T cpu cfg AllocEntry.reprReturn
      iprop(P ∗ Q) AllocEntry.installRows AllocEntry.leavePC iprop(w.own cpu ∗ S))
    (out : φ w) (rest : IProp GF) :
    Binary.path phys T cpu cfg AllocEntry.reprReturn
      iprop((P ∗ Q ∗ R) ∗ rest) AllocEntry.installRows AllocEntry.leavePC
      iprop(∃ z : State, ⌜φ z⌝ ∗ z.own cpu ∗ (S ∗ R) ∗ rest) := by
  apply (store.frame iprop(R ∗ rest)).consequence
  · iintro ⟨⟨Hw,Hp,Hc⟩,Hrest⟩
    iframe Hw Hp Hc Hrest
  iintro ⟨⟨Hz,Hp⟩,Hc,Hrest⟩
  iexists w
  iframe Hz Hp Hc Hrest
  ipureintro
  exact out

theorem toStore (h : Reached img b s u r a x word) (small : Cursor.wide b.limit = false)
    (atCache : AtCache img b s u t a word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.exitPC
      iprop(t.own cpu ∗ pages b real r a word) storeRows AllocEntry.leavePC
      iprop(∃ z : State, ⌜Stored img b s u z r a word⌝ ∗ z.own cpu ∗ expandedPages b real r a word) := by
  have start := toClaim (real := real) (rsw := rsw) cpu hc image p cov ram h small atCache
  refine Binary.path.bind (post := fun w => Encoded img b s u w r a word)
    (own := fun w => iprop((w.own cpu ∗ pair b r a (table word (count b))) ∗ otherPages b real r a))
    (xs := claimRows) (ys := AllocEntry.installRows) start ?_
  intro w out
  obtain ⟨z,step,done⟩ := AllocEntry.Install.runAt (rsw := rsw) cpu hc image p cov ram
    (out.input p h small) (table word (count b))
  exact frameStore (P := w.own cpu) (Q := block (a+4096) 4096 (table word (count b)))
    (S := block (a+4096) 4096 (extended b r a word))
    (R := block (newPage b r a) 4096 (fun _ => 0))
    (φ := fun z => Stored img b s u z r a word) cpu step ⟨w,out,done⟩ (otherPages b real r a)

end M0.Runtime.Kspace.Table.Boot.Linear
