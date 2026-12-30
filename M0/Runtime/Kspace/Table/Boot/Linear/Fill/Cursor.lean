import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Descriptors
import M0.Runtime.Kspace.Table.Cursor.New.Root

/-! The descriptor cursor occupies a different upper-half range
and uses the locking level selected from the rounded allocation. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

open FrameMeta

def descriptorEnd (b : BootConfig) := descriptorStart b + Descriptor.amount b
def descriptorLevel (b : BootConfig) := DirectMap.Next.order (Descriptor.amount b)

theorem descriptorOrder (p : Plan b) (small : Cursor.wide b.limit = false) :
    descriptorLevel b =
      if 2^30 ≤ bytesFor b.ram then 3 else if 2^21 ≤ bytesFor b.ram then 2 else 1 := by
  have bound := (descriptorRange p small).2.2.1
  rw [descriptorLevel,DirectMap.Next.order_eq,ite_eq_right (by omega),
    (Descriptor.sizes p.valid).2.2.2.1]

theorem Complete.rootAligned (h : Complete img b s z r a x word)
    (small : Cursor.wide b.limit = false) : a.toNat % 4096 = 0 := by
  obtain ⟨_,final⟩ := h.mapping
  obtain ⟨_,advanced,_⟩ := final.trace
  obtain ⟨_,reached,_⟩ := advanced.trace
  obtain ⟨_,first⟩ := reached.first
  obtain ⟨seen,_⟩ := first.install small
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := seen.edits small
  exact closed.frame.aligned

theorem Complete.request (h : Complete img b s z r a x word)
    (p : Plan b) (small : Cursor.wide b.limit = false) :
    Cursor.New.Request z a cursorDepth DirectMap.Next.location (descriptorLevel b)
      (descriptorStart b) (descriptorEnd b) := by
  obtain ⟨t,call,size⟩ := h.next p small
  have fields := call.fields p
  unfold DescriptorFields at fields
  dsimp only at fields
  obtain ⟨addr,pos,_,stop,full⟩ := descriptorRange p small
  rw [size,← show descriptorStart b = Slot.va (trackedStart b) 0 from rfl,full] at fields
  obtain ⟨stack,out,table,token,loc,interval,rank,_,_,_,low,high,space⟩ := fields
  refine ⟨⟨⟨cursorRoom,by decide +kernel⟩,space,stack,loc,token,rank,interval,low,high,
    ?_,?_,?_,?_⟩,out,table,call.root,h.rootAligned small⟩
  · rw [descriptorOrder p small]
    split
    · exact .inr (.inr (.inl rfl))
    split
    · exact .inr (.inl rfl)
    exact .inl rfl
  · rw [BitVec.ult_iff_toNat_lt,descriptorEnd,stop,addr]
    rw [(Descriptor.sizes p.valid).2.2.2.1] at pos
    omega
  · rw [BitVec.ult_iff_toNat_lt,addr]
    change 0xffff7fffffffffff < _
    omega
  rw [descriptorEnd,stop,addr]
  have page := (trackedBounds b.ram).2.2
  unfold bytesFor
  constructor <;> omega


end M0.Runtime.Kspace.Table.Boot.Linear.Fill
