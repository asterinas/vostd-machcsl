import M0.Runtime.Kspace.Table.Boot.Replace
import M0.Runtime.Kspace.Table.Boot.Install.Preserve

/-! The CPU-local cache survives each direct-map leaf installation.
The initialized pages are distinct from the locked table, so the lock
and count stores cannot touch their frame descriptors. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {img : Image} {b : BootConfig} {src s t z : State} {a pa word old : PAddr}
    {r : FreeRAM} {x : BitVec 32} {i : Nat} {n : BitVec 16} {xs : List PAddr}

theorem Inspected.localPages (h : Inspected img b s r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    (a+4096) ∉ (result b r a).cache.pending.reverse ∧
    Pages b s.mem (result b r a).cache.pending.reverse (result b r a).cache.count := by
  obtain ⟨_,⟨_,_,_,closed,_⟩,_,_,_,_,one,two,three,four,five⟩ := h.edits small
  have hit := (h.vacant p cov small).2.2
  obtain ⟨node,_,fresh,_⟩ := closed.archive.children _ hit
  have away : (a+4096) ∉ (result b r a).cache.pending.reverse :=
    fun mem => fresh (List.mem_reverse.mp mem)
  have below : initStackPA.toNat + initStackSize ≤ initRoPA.toNat := by decide +kernel
  have saved := closed.ready.pages.stack p one below
  have guarded := saved.lower p two (by decide +kernel) (by decide +kernel)
  have prior := guarded.stack p three below
  have locked := prior.descriptor p node.frame away four
    (by rw [Cursor.Lock.fieldAt p node.frame]; omega)
    (by rw [Cursor.Lock.fieldAt p node.frame]; omega)
  exact ⟨away,locked.stack p five below⟩

namespace Install

theorem Post.localPages (h : Post b s t a pa word i n) (p : Plan b)
    (frame : Slot.Frame b a) (away : a ∉ xs) (pages : Pages b s.mem xs old) :
    Pages b t.mem xs old := by
  obtain ⟨_,⟨_,⟨_,_,prior,⟨_,setup,count⟩,item⟩,done⟩,address⟩ := h
  have pushed := pages.stack p prior.writes (by decide +kernel)
  have entered := pushed.stack p setup.writes (by decide +kernel)
  obtain ⟨_,tag,increment⟩ := count.edits
  have marked := entered.stack p tag (by decide +kernel)
  have updated := marked.descriptor p frame away increment (Nat.le_refl _) (by omega)
  have filled := updated.stack p item.writes (by decide +kernel)
  have encoded := filled.stack p done.writes (by
    rw [Borrow.Encode.slot,Borrow.Encode.localSP,item.stack]
    decide +kernel)
  exact encoded.stack p address.writes (by
    rw [DirectMap.PTE.Return.copyAt cursorRoom setup count item done]
    decide +kernel)

theorem Finished.localPages (h : Finished b src s t z a pa i)
    (post : Post b s t a pa word i n) (p : Plan b)
    (frame : Slot.Frame b a) (away : a ∉ xs) (pages : Pages b s.mem xs old) :
    Pages b z.mem xs old :=
  (post.localPages p frame away pages).stack p h.stackWrites (by decide +kernel)

end Install
end M0.Runtime.Kspace.Table.Boot
