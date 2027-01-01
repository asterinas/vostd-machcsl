import M0.Runtime.Kspace.Table.Boot.Install.Proof
import M0.Runtime.Kspace.Table.DirectMap.PTE.Return.Client

/-! The descriptor halfword increment is local to the locked child.
An independently tracked frame retains its count, including when
the two descriptors share the same metadata page. -/
namespace M0.Runtime.Kspace.Table.Boot.Install
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

variable {exec : Bool}
variable {b : BootConfig} {s t u v : State} {a pa word : PAddr}
    {i : Nat} {n : BitVec 16} {f : Bytes}

open Report (Word)
variable {root : PAddr} {m : BitVec 16}

/-- Every insertion writes to the stack on either side of one
descriptor update. The result is independent of the leaf level. -/
theorem Insert.Post.edits {l : DirectMap.Page}
    (h : Insert.Post b s v a l pa word i n exec) (p : Plan b) (frame : Slot.Frame b a) :
    ∃ first second, Writes s.mem first initStackPA initStackSize ∧
      Writes first second (Slot.pa b a 0) 2 ∧ Writes second v.mem initStackPA initStackSize ∧
      Word v.mem (Slot.pa b a 0) 2 (n+1) := by
  obtain ⟨t,⟨w,⟨_,⟨_,setup,count⟩,item⟩,done⟩,address⟩ := h
  obtain ⟨_,ret,node⟩ := count.edits
  have copied := Return.copyAt cursorRoom setup count item done
  have spill := DirectMap.PTE.Encode.spill cursorRoom (by decide +kernel) item
  have encoded : Writes w.mem t.mem initStackPA initStackSize := by
    have left := spill.adjacent
    have top := spill.endAt
    have bound : 16 ≤ Setup.depth cursorDepth ∧ Setup.depth cursorDepth ≤ initStackSize :=
      by decide +kernel
    exact done.writes.widen (by omega) (by omega)
  have saved : Writes t.mem v.mem initStackPA initStackSize :=
    address.writes.widen (by rw [copied]; omega) (by rw [copied]; decide +kernel)
  have after := (item.writes.widen (by decide +kernel) (by decide +kernel)).trans
    (encoded.trans saved)
  exact ⟨_,_,(setup.writes.widen (by decide +kernel) (by decide +kernel)).trans
    (ret.widen (by decide +kernel) (by decide +kernel)),node,after,
    after.keep count.count (.inl (Nat.le_trans Cursor.Dfs.Root.stackBelow
      (frame.afterDataAt p 0 (by decide))))⟩

theorem Post.headers (h : Post b s v a pa word i n) (p : Plan b)
    (held : Cursor.Lock.Held b s.mem a b.limit) (parent : Slot.Frame b root)
    (diff : root ≠ a) (header : Word s.mem (Slot.pa b root 0) 2 m) :
    Cursor.Lock.Held b v.mem a b.limit ∧ Word v.mem (Slot.pa b root 0) 2 m ∧
    Word v.mem (Slot.pa b a 0) 2 (n+1) := by
  obtain ⟨t,⟨w,⟨u,z,prior,vacant,item⟩,done⟩,address⟩ := h
  have insert : Insert.Post b u v a (.large (DirectMap.first b.limit)) pa word i n :=
    ⟨t,⟨w,⟨z,vacant,item⟩,done⟩,address⟩
  obtain ⟨_,_,before,node,after,child⟩ := insert.edits p held.frame
  have lock := (prior.held p cursorRoom held).keep p before (Nat.le_refl _)
  have high := Nat.le_trans Cursor.Dfs.Root.stackBelow (parent.afterDataAt p 0 (by decide))
  have saved := prior.keep cursorRoom header (Nat.le_trans (by decide +kernel) high)
  have apart := PushFront.distinct p parent held.frame diff 0
  refine ⟨(Count.keepLock p lock node).keep p after (Nat.le_refl _),
    after.keep (node.keep (before.keep saved (.inl high)) ?_) (.inl high),child⟩
  unfold M0.apart at apart ⊢
  omega

end M0.Runtime.Kspace.Table.Boot.Install
