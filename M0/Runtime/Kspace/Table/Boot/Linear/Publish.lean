import M0.Runtime.Kspace.Table.Boot.Linear.Claim
import M0.Runtime.Kspace.Table.AllocEntry.Install.Spec

/-! The entry passed by the mapper starts at the top of the callee
frame. Its parent descriptor lives in a separate cursor guard. Keep
both reads valid through the allocator, lock and encoder. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open DirectMap
open AllocEntry.Success (Packed)

variable {b : BootConfig} {s t u v : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage}

def pointer (b : BootConfig) (r : FreeRAM) (a : PAddr) := Encode.encoded (newPage b r a) 0

theorem Encoded.input (h : Encoded img b s u t r a word) (p : Plan b)
    (entry : Reached img b s u r a x word) (small : Cursor.wide b.limit = false) :
    AllocEntry.Install.InputAt b t (a+4096) entrySP (parentRef b) (count b) (pointer b r a)
      (BitVec.ofNat 16 (count b)) := by
  obtain ⟨_,ret,packed⟩ := h.trace
  obtain ⟨_,_,call,eq,_,_,served⟩ := ret.pick
  have root := call.live.held.frame
  have keep := (served.preserved p root cacheRoom.lower).trans
    (packed.preservedFromRequest p root served.input.frame (entry.distinct small eq).1
      callRoom (by decide +kernel))
  obtain ⟨_,_,_,_,_,arg,parent,_⟩ := call.args
  have addr := (packed.keeps 8 (by decide)).trans ((served.post.kept 8 (by decide)).trans arg)
  have guard := (packed.keeps 20 (by decide)).trans ((served.post.kept 20 (by decide)).trans parent)
  obtain ⟨_,fresh,enc⟩ := packed.trace
  obtain ⟨_,_,_,locked,_⟩ := fresh.trace
  have ref : parentRef b = Stack.addr cursorDepth + 48 + 32 + 8 := by
    rw [parentRef,Check.guardVA,Check.offset,Cursor.New.Pack.selected,small]
    rfl
  obtain ⟨_,req,rfl⟩ := call.trace
  obtain ⟨_,v,_,vacant,layout,rfl⟩ := req.trace
  have position := (callRoom.writes v).keep vacant.index.2
    (.inl (by rw [callRoom.pastSpills,entrySP,callRoom.frame.second]; omega))
  refine ⟨addr,enc.encoded,guard,(enc.keeps 23 (by decide)).trans locked.bias,
    ⟨layout.desc.1,keep.keep layout.desc.2 (.inl ?_)⟩,
    ⟨vacant.index.1,keep.keep position (.inl (by decide +kernel))⟩,
    keep.keep call.live.child (.inr (.inl ⟨Nat.le_refl _,by omega⟩)),root,call.live.region,
    layout.pte.1,keep.has ⟨_,layout.pte.2⟩,?_,count_lt small⟩
  · rw [ref]
    decide +kernel
  rw [ref]
  decide +kernel

end M0.Runtime.Kspace.Table.Boot.Linear
