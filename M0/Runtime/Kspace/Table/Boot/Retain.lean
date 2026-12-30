import M0.Runtime.Kspace.Table.Boot.Encode
import M0.Runtime.Kspace.Table.DirectMap.PTE.Address
import M0.Runtime.Kspace.Table.DirectMap.PTE.Return.Client

/-! Before publishing the first leaf, only the entry copy on the
caller's stack has changed since encoding it. The cursor still
holds the lock on the child. Its own counter records the reserved
slot while the root still contains all 256 nonleaf entries. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap.PTE
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t u v : State} {r : FreeRAM}
    {a word : PAddr} {x : BitVec 32}

theorem Encoded.headers (h : Encoded img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (address : Address.Post t v (a+4096) 0) :
    Cursor.Lock.Held b v.mem (a+4096) b.limit ∧
    Word v.mem (Slot.pa b a 0) 2 256 ∧
    Word v.mem (Slot.pa b (a+4096) 0) 2 1 := by
  obtain ⟨w,encoder,done⟩ := h
  obtain ⟨lock,root,child,_⟩ := encoder.fields p cov small
  obtain ⟨seen,_,_,_,⟨_,setup,count⟩,item⟩ := encoder
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := seen.edits small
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
  exact ⟨held,keep closed.frame root,keep lock.frame child⟩

theorem Encoded.returnReady (h : Encoded img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (address : Address.Post t v (a+4096) 0) :
    ∃ u, DirectMap.Replace.Post s u (a+4096) cursorDepth b.limit 0 ∧
      Return.Ready v u.regs cursorDepth ∧
      Word v.mem (physical (Setup.parent cursorDepth + 8)) 1 4 := by
  obtain ⟨_,⟨seen,u,_,prior,vacant,item⟩,done⟩ := h
  have frame := seen.firstFrame p cov small
  have lower : 320 ≤ cursorDepth := by decide +kernel
  exact ⟨u,prior,Return.fromAddress p cursorRoom lower frame prior vacant item done address,
    Return.retained cursorRoom lower vacant item done address⟩

end M0.Runtime.Kspace.Table.Boot
