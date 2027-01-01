import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Spec

/-! The parent entry occupies 24 bytes in Cursor::new, separated
from the parent guard. The callee spills below that entire frame. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {l : BitVec 8} {rank : PAddr} {i d : Nat} {xs : List PAddr}

theorem top (deep : 384 ≤ d) : AllocEntry.top (Cursor.Child.depth d) = Cursor.New.sp d := by
  unfold AllocEntry.top Cursor.Child.depth
  rw [show d - 336 + 96 = d - 240 by omega]
  rfl

theorem argAt (layout : Cursor.New.Layout d) :
    (physical (arg d)).toNat = initStackPA.toNat + (d-240+64) :=
  (layout.slot 64).2

theorem refAt (layout : Cursor.New.Layout d) :
    (physical (refPtr d)).toNat = initStackPA.toNat + (d-240+128) :=
  (layout.slot 128).2

theorem site (layout : Cursor.New.Layout d) (deep : 384 ≤ d) :
    CallbackSite (Cursor.Child.depth d) (arg d) := by
  have aligned := layout.room.aligned
  have upper := layout.room.upper
  have entry : arg d = Stack.addr (d-240+64) := Stack.plus (d-240) 64
  refine ⟨⟨by unfold Cursor.Child.depth; omega,by unfold Cursor.Child.depth; omega⟩,by unfold Cursor.Child.depth; omega,?_,?_⟩
  · rw [entry]
    exact Table.Enter.layout _ (by omega) (by omega)
  have base := layout.base
  change (physical (Cursor.New.sp d)).toNat + 240 = initStackPA.toNat + d at base
  rw [top deep,argAt layout]
  omega

theorem Request.saved (h : Request b s u a l rank d source hi i) :
    (physical (refPtr d)).toNat + 8 ≤ initStackPA.toNat + initStackSize := by
  rw [refAt h.layout]
  have := h.layout.room.upper
  have := h.layout.depth
  omega

theorem Inputs.invocation (h : Inputs img b s a fresh old word xs) (p : Plan b)
    (request : Request b s u a l rank d source hi i)
    (sent : Cursor.Child.SentAt b s c a l rank d source hi i)
    (call : AllocEntry.Indirect b c a (Cursor.Child.depth d) (arg d) (refPtr d) 0 l)
    (deep : 384 ≤ d) :
    Invocation img b c a fresh old word l 0 (Cursor.Child.depth d) (arg d) (refPtr d) i xs := by
  obtain ⟨lockNow,count,_,_,_,entry⟩ := sent.locked p
  obtain ⟨m,_,lock,save,record⟩ := sent.edits
  obtain ⟨_,_,_,_,_,_,_,kept⟩ := sent.registers
  have pos := Cursor.Lock.fieldAt p request.frame
  have first : Stock img b m (xs ++ [fresh]) old word := by
    rcases lock with rfl|edit
    · exact h.stock
    exact h.stock.descriptor p request.frame h.away edit (by omega) (by omega)
  have saved := first.stack p save
    (Nat.le_trans request.saved AllocEntry.Success.between.1)
  have layout := request.layout
  have stored := saved.stack p record (Nat.le_trans (by
    rw [argAt layout]
    have := layout.room.upper
    omega) AllocEntry.Success.between.1)
  refine ⟨⟨(kept 3 (by decide)).trans h.gp,h.parent,h.region,stored,h.away,h.spent⟩,
    site layout deep,call,lockNow,count,?_,request.bound,?_,request.saved⟩
  · rw [arg,BitVec.add_assoc,show (64 : PAddr) + 16 = 80 by rfl]
    exact entry.index
  rw [argAt layout,refAt layout]
  omega

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
