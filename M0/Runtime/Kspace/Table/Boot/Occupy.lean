import M0.Runtime.Kspace.Table.Boot.Replace
import M0.Runtime.Kspace.Table.DirectMap.PTE.Vacant.Link

/-! Count the first direct-map leaf before its PTE is encoded.
The descriptor count has advanced while the page is still empty. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap.PTE

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}

def Counted (img : Image) (b : BootConfig) (t : State) (r : FreeRAM) (a : PAddr)
    (x : BitVec 32) :=
  ∃ s, Replacing img b s r a x ∧ Vacant.Post b s t (a+4096) cursorDepth (.large (DirectMap.first b.limit)) 0 0 (DirectMap.Check.idx b.limit)

theorem Counted.fields (h : Counted img b t r a x) (p : Plan b)
    (cov : Descriptor.covered b) (small : Cursor.wide b.limit = false) :
    Cursor.Lock.Held b t.mem (a+4096) b.limit ∧
    Report.Word t.mem (Slot.pa b a 0) 2 256 ∧
    Report.Word t.mem (Slot.pa b (a+4096) 0) 2 1 ∧
    Report.Word t.mem (physical (Setup.parent cursorDepth + 8)) 1 4 ∧
    DirectMap.Replace.Pass.Record t.mem (DirectMap.Replace.depth cursorDepth)
      (DirectMap.Check.guardVA b.limit cursorDepth) 0 (Enter.ord 0) := by
  obtain ⟨_,prior,post⟩ := h
  have lock := (prior.arguments p cov small).1
  have header := (prior.headers p cov small).1
  obtain ⟨_,seen,_⟩ := prior
  obtain ⟨_,⟨_,_,_,closed,_⟩,_⟩ := seen.edits small
  have diff : a ≠ a+4096 := by
    intro eq
    exact (by decide : (4096 : PAddr) ≠ 0) (BitVec.add_right_eq_self.mp eq.symm)
  exact ⟨post.held p cursorRoom lock,
    post.sibling p cursorRoom lock.frame closed.frame diff header,post.count,post.absent,
    by simpa only [DirectMap.Check.firstGuard,DirectMap.Check.idx,small,Bool.false_eq_true,↓reduceIte] using
      post.record p cursorRoom lock.frame⟩

end M0.Runtime.Kspace.Table.Boot
