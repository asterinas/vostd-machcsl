import M0.Runtime.Kspace.Table.Boot.Linear.BaseCall
import M0.Runtime.Kspace.Table.Boot.Linear.BaseFacts
import M0.Runtime.Kspace.Table.Boot.Linear.LeafInput

/-! The last descent gives a level-one descriptor and retains the
mapping request. Both now use the same replacement proof as level two. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

variable {b : BootConfig} {s t u z w j y v : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32}

theorem BaseCall.input [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (visit : BaseCall b y v) (p : Plan b) (cov : Descriptor.covered b)
    (h : Attached img b s u t r a word) (entry : Reached img b s u r a x word)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (base : tailPage b = .base)
    (post : DirectMap.Resume.Post t z (Stack.addr cursorDepth + 48) (Slot.va (newPage b r a) 0) .third)
    (deep : Deeper b z w (newPage b r a)) (attached : Reattached img b w j r a word)
    (after : AfterSecond b j y (nestedPage b r a)) :
    owns (GF := GF) v.mem ⊢ ⌜PTE.Vacant.Ready b v (nestedPage b r a) cursorDepth
      .base 0 0 (offset (count b)) 0 (direct (offset (count b))) ∧
      PTE.Encode.ISA v.mem word b.harts⌝ := by
  obtain ⟨req,frame,data,cell⟩ := attached.facts p cov h entry small rest base post deep
  obtain ⟨_,step,args⟩ := after.trace
  exact SlotCall.input visit p step args rfl req frame data cell

end M0.Runtime.Kspace.Table.Boot.Linear
