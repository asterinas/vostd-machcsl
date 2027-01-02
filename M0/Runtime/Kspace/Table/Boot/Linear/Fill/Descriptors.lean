import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Close
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Length

/-! Interpret the next cursor's arguments at the kernel call site.
The two callee-saved registers give the allocated descriptor byte
count, including the final page's unused descriptor slots. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

open FrameMeta

def physicalBounds (b : BootConfig) (a : PAddr) :=
  ((Track.region b).base,Descriptor.amount b + (Track.region b).base,Slot.va a 0)

theorem initialBounds (p : Plan b) (small : Cursor.wide b.limit = false)
    (h : FirstMapping img b s t r a x word) :
    savedBounds t = physicalBounds b a := by
  obtain ⟨_,src,_,mapped,_,finished⟩ := h.install small
  obtain ⟨_,_,sent⟩ := mapped.choose_spec.2.trace
  obtain ⟨_,_,_,kept,_⟩ := finished.fields sent.ra
  obtain ⟨q,⟨_,_,_,_,seg,root⟩,post⟩ := mapped
  rw [boundsRestored (s := src) kept,post.saved,savedBounds,seg.2,seg.1,root]
  change ((Track.region b).base,(Descriptor.pages b <<< 12) + (Track.region b).base,Slot.va a 0) = _
  rw [(Descriptor.rounded p.valid).2]
  rfl

theorem Complete.endpoints (h : Complete img b s z r a x word)
    (p : Plan b) (small : Cursor.wide b.limit = false) :
    ∃ t, DescriptorCall b t z a word (Cursor.Dfs.slice b.limit).stop ∧
      savedBounds t = physicalBounds b a := by
  obtain ⟨v,out,finish⟩ := h.trace
  rw [(releaseBounds out.bounds small).2]
  by_cases zero : b.limit.toNat % 2^30 = 0
  · rw [ite_eq_left zero,Nat.add_zero]
    rw [ite_eq_left zero] at finish
    subst z
    obtain ⟨_,t,reached,call⟩ := out.aligned zero
    obtain ⟨_,first,eq⟩ := reached.physicalBounds zero
    exact ⟨t,call.toDescriptorCall,eq.trans (initialBounds p small first)⟩
  rw [ite_eq_right zero]
  rw [ite_eq_right zero] at finish
  obtain ⟨_,first,eq⟩ := out.physicalBounds zero
  exact ⟨v,finish.toDescriptorCall,eq.trans (initialBounds p small first)⟩

theorem Complete.next (h : Complete img b s z r a x word)
    (p : Plan b) (small : Cursor.wide b.limit = false) :
    ∃ t, DescriptorCall b t z a word (Cursor.Dfs.slice b.limit).stop ∧
      DirectMap.Next.length t.regs = Descriptor.amount b := by
  obtain ⟨t,call,eq⟩ := h.endpoints p small
  refine ⟨t,call,?_⟩
  change (savedBounds t).2.1 - (savedBounds t).1 = _
  rw [eq,physicalBounds,BitVec.add_sub_cancel]

def descriptorStart (b : BootConfig) := Slot.va (trackedStart b) 0

theorem descriptorRange (p : Plan b) (small : Cursor.wide b.limit = false) :
    let base := descriptorStart b
    let size := Descriptor.amount b
    base.toNat = 0xffffe00000000000 + trackedBase b.ram / 64 ∧
    0 < size.toNat ∧ size.toNat ≤ 2^33 ∧
      (base + size).toNat = 0xffffe00000000000 + trackedBase b.ram / 64 + bytesFor b.ram ∧
      DirectMap.Next.covered base size = size := by
  dsimp only
  obtain ⟨pos,eq,_,_⟩ := countBounds p.valid
  have bytes := (Descriptor.sizes p.valid).2.2.2.1
  have hi := (endpoints p.valid).2
  simp only [Cursor.wide,decide_eq_false_iff_not] at small
  have width : 0 < bytesFor b.ram ∧ bytesFor b.ram ≤ 2^33 := by
    unfold bytesFor
    unfold pageCount at pos ⊢
    omega
  have addr : (descriptorStart b).toNat = 0xffffe00000000000 + trackedBase b.ram / 64 := by
    rw [descriptorStart,Slot.va,BitVec.add_zero,BitVec.toNat_add,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,Mark.tracked p]
    change (trackedBase b.ram / 64 + 0xffffe00000000000) % 2^64 = _
    omega
  have stop : (descriptorStart b + Descriptor.amount b).toNat =
      0xffffe00000000000 + trackedBase b.ram / 64 + bytesFor b.ram := by
    rw [BitVec.toNat_add,addr,bytes]
    omega
  refine ⟨addr,by omega,by omega,stop,?_⟩
  exact ite_eq_left (BitVec.ult_iff_toNat_lt.mpr (by omega))

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
