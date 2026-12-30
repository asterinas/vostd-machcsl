import M0.Runtime.Kspace.Table.Boot.Address
import M0.Runtime.Kspace.Table.Boot.Install.Return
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
  have post := h.installed small address
  obtain ⟨_,⟨seen,_⟩,_⟩ := h
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := seen.edits small
  have diff : a ≠ a+4096 := by
    intro eq
    exact (by decide : (4096 : PAddr) ≠ 0) (BitVec.add_right_eq_self.mp eq.symm)
  exact post.headers p (seen.childLock p cov small) closed.frame diff (seen.rootCount p cov small)

theorem Encoded.returnReady (h : Encoded img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false)
    (address : Address.Post t v (a+4096) 0) :
    ∃ u, DirectMap.Replace.Post s u (a+4096) cursorDepth b.limit 0 ∧
      Return.Ready v u.regs cursorDepth ∧
      Word v.mem (physical (Setup.parent cursorDepth + 8)) 1 4 := by
  have post := h.installed small address
  obtain ⟨_,⟨seen,_⟩,_⟩ := h
  simpa only [DirectMap.Check.idx,small,Bool.false_eq_true,↓reduceIte] using
    post.entryReady p (seen.firstFrame p cov small)

end M0.Runtime.Kspace.Table.Boot
