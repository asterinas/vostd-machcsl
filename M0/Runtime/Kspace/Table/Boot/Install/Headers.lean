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

variable {b : BootConfig} {s t u v : State} {a pa word : PAddr}
    {i : Nat} {n : BitVec 16} {f : Bytes}

open Report (Word)
variable {root : PAddr} {m : BitVec 16}

theorem Prepared.headers (h : Prepared b s t a pa i n) (p : Plan b)
    (held : Cursor.Lock.Held b s.mem a b.limit) (parent : Slot.Frame b root)
    (diff : root ≠ a) (header : Word s.mem (Slot.pa b root 0) 2 m) :
    Cursor.Lock.Held b t.mem a b.limit ∧ Word t.mem (Slot.pa b root 0) 2 m ∧
    Word t.mem (Slot.pa b a 0) 2 (n+1) := by
  obtain ⟨_,_,prior,vacant,item⟩ := h
  have before := prior.held p cursorRoom held
  have high := Nat.le_trans Cursor.Dfs.Root.stackBelow (parent.afterDataAt p 0 (by decide))
  have saved := prior.keep cursorRoom header (Nat.le_trans (by decide +kernel) high)
  have top := vacant.sibling p cursorRoom held.frame parent diff saved
  have low : (physical (Setup.sp cursorDepth + 8)).toNat + 16 ≤
      initStackPA.toNat + initStackSize := by decide +kernel
  have sub := Nat.le_trans Cursor.Dfs.Root.stackBelow (held.frame.afterDataAt p 0 (by decide))
  exact ⟨(vacant.held p cursorRoom before).keep p item.writes low,
    item.writes.keep top (.inl (Nat.le_trans low high)),
    item.writes.keep vacant.count (.inl (Nat.le_trans low sub))⟩

theorem Post.headers (h : Post b s v a pa word i n) (p : Plan b)
    (held : Cursor.Lock.Held b s.mem a b.limit) (parent : Slot.Frame b root)
    (diff : root ≠ a) (header : Word s.mem (Slot.pa b root 0) 2 m) :
    Cursor.Lock.Held b v.mem a b.limit ∧ Word v.mem (Slot.pa b root 0) 2 m ∧
    Word v.mem (Slot.pa b a 0) 2 (n+1) := by
  obtain ⟨t,⟨w,encoder,done⟩,address⟩ := h
  obtain ⟨lock,root,child⟩ := encoder.headers p held parent diff header
  obtain ⟨_,_,_,⟨_,setup,count⟩,item⟩ := encoder
  have copied := Return.copyAt cursorRoom setup count item done
  have returnLow : (Borrow.Encode.slot w.regs).toNat + 16 ≤
      initStackPA.toNat + initStackSize := by
    have spill := DirectMap.PTE.Encode.spill cursorRoom (by decide +kernel) item
    have left := spill.adjacent
    have top := spill.endAt
    have bound : Setup.depth cursorDepth ≤ initStackSize := by decide +kernel
    omega
  have copyLow : (physical (t.regs.get 8 + 8)).toNat + 8 ≤
      initStackPA.toNat + initStackSize := by rw [copied]; decide +kernel
  have held := (lock.keep p done.writes returnLow).keep p address.writes copyLow
  have keep {q : PAddr} (frame : Slot.Frame b q) {n : BitVec 16}
      (wrd : Word w.mem (Slot.pa b q 0) 2 n) : Word v.mem (Slot.pa b q 0) 2 n := by
    have high := Nat.le_trans Cursor.Dfs.Root.stackBelow (frame.afterDataAt p 0 (by decide))
    have encoded := done.writes.keep wrd (.inl (Nat.le_trans returnLow high))
    exact address.writes.keep encoded (.inl (Nat.le_trans copyLow high))
  exact ⟨held,keep parent root,keep lock.frame child⟩

end M0.Runtime.Kspace.Table.Boot.Install
