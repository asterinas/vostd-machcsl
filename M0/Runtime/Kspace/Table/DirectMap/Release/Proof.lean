import M0.Runtime.Kspace.Table.DirectMap.Release.Spec
import M0.Runtime.Kspace.Table.DirectMap.Release.Enter.Push
import M0.Runtime.Kspace.Table.Unlock.Proof

/-! Transfer the guard, stack, and descriptor resources through the
prologue and the read-only reverse scan. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000
open Cursor.Dfs.Start (Slice)

variable {b : BootConfig} {s t u v : State} {a : PAddr} {d : Nat} {r : Slice} {f : Bytes}

theorem Ready.finish (h : Ready b s a d r f) (p : Plan b) (out : Enter.Post b s u a d r)
    (scan : Scan.Post u v r.first) : Finish.Ready b s v a d := by
  have high := Nat.le_trans Cursor.Dfs.Root.stackBelow (Unlock.flag_high h.frame p)
  refine ⟨⟨h.frame,(scan.keeps 8 (by decide)).trans out.node,?_⟩,h.room.layout,?_,
    (scan.keeps 2 (by decide)).trans out.stack,?_,(scan.keeps 3 (by decide)).trans out.gp,
    (scan.keeps 4 (by decide)).trans out.tp⟩
  · rw [scan.mem]
    obtain ⟨z,word⟩ := h.flag
    exact ⟨z,out.writes.keep word (.inl (Nat.le_trans h.room.below high))⟩
  · rw [scan.mem]
    exact out.saved
  rw [h.stack,show Enter.bytes.signExtend 64 = BitVec.ofNat 64 112 by decide,
    Enter.sp,Stack.plus,Nat.sub_add_cancel h.room.lower]

theorem Post.restored (h : Post b s t a d r) : Cursor.Dfs.Empty.Restored s t := by
  obtain ⟨_,_,_,_,done⟩ := h.trace
  exact done.toRestored

theorem Post.unlocked (h : Post b s t a d r) : Report.Word t.mem (Unlock.flag b a) 1 0 := by
  obtain ⟨_,_,_,_,done⟩ := h.trace
  exact done.unlocked

theorem Post.writes (h : Post b s t a d r) :
    ∃ m, Writes s.mem m (physical (Enter.sp d)) 112 ∧ Writes m t.mem (Unlock.flag b a) 1 := by
  obtain ⟨u,v,entered,scan,done⟩ := h.trace
  exact ⟨v.mem,by rw [scan.mem]; exact entered.writes,done.writes⟩

end M0.Runtime.Kspace.Table.DirectMap.Release
