import M0.Runtime.Kspace.Table.Boot.Publish
import M0.Runtime.Kspace.Table.Boot.Install.Return

/-! The first request is the instance at physical address zero,
in slot zero of the first child, with no earlier occupied entries. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t : State} {r : FreeRAM}
    {a word : PAddr} {x : BitVec 32}

theorem Published.install (h : Published img b s t r a x word)
    (small : Cursor.wide b.limit = false) :
    ∃ u v, DirectMap.Replace.Post s u (a+4096) cursorDepth b.limit 0 (direct 0) 0 ∧
      Install.Post b s v (a+4096) 0 word 0 0 ∧ Return.Post v t u.regs := by
  obtain ⟨u,v,prior,⟨_,encoded,address⟩,back,_⟩ := h
  refine ⟨u,v,?_,encoded.installed small address,back⟩
  simpa only [DirectMap.Check.idx,small,Bool.false_eq_true,↓reduceIte] using prior

theorem Published.returnReady (h : Published img b s t r a x word) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    DirectMap.Replace.Return.Ready t s.regs cursorDepth := by
  obtain ⟨_,_,prior,post,back⟩ := h.install small
  obtain ⟨_,_,_,⟨_,⟨_,⟨seen,_⟩,_⟩,_⟩,_⟩ := h
  exact post.replaceReady p (seen.firstFrame p cov small) (seen.vacant p cov small).1.stack prior back

end M0.Runtime.Kspace.Table.Boot
