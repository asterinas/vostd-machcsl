import M0.Runtime.Metadata.Borrow.Next.Spec
import M0.Runtime.Metadata.Borrow.Segment.Pointer

/-! Preserve every captured argument through leaf construction.
The same Index and Lookup contracts handle all subsequent iterations. -/
namespace M0.Runtime.Metadata.Borrow.Next
open MachCSL M0.Early M0.Mapped Pools
open Allocation (Plan Page Fields imageBank metaFrame)
open FrameMeta (metaSP trackedStart)
open Unwind (rootSP)
open Captured.Pool (moveFields)

set_option maxRecDepth 32768
set_option maxHeartbeats 1450000

variable {s t u : State} {b : BootConfig} {c : Cursors} {i a n root pte : PAddr}

theorem afterLeaf (live : Captured.Live b c s i) (post : Leaf.Post s t a n) :
    Ready b c t (i+1) := by
  have safe := post.preserved
  obtain ⟨m,arg,spill⟩ := post.trace
  have fields := moveFields (moveFields live.fields arg) spill
  refine ⟨live.toSlots.keep safe,fields,safe.word live.untracked,post.sp,?_,
    by rw [post.index,live.index],?_,?_,?_,?_,?_,?_⟩
  all_goals try unfold bootGP
  all_goals rw [post.keeps _ (by decide)]
  exact live.info
  exact live.allocator
  exact live.window
  exact live.linear
  exact live.one
  exact live.indexMask
  exact live.gp

theorem Ready.atIndex (h : Ready b c s i) :
    Index.Ready s (metaSP+16) (trackedStart b) KA.rootPageTable := by
  refine ⟨?_,h.start,?_,h.window,h.indexMask⟩
  · rw [h.sp]; exact h.startPtr
  rw [h.sp]; exact h.root

theorem Ready.atLookup (h : Ready b c s i) (p : Plan b) (map : Descriptor.covered b)
    (hi : i < Descriptor.pages b) (index : Index.Post s t (trackedStart b) KA.rootPageTable) :
    Lookup.Ready t (metaSP+32) (selectedCursor b).tail Lookup.rootPA :=
  Lookup.fromSlots p map (by rw [h.index]; exact hi) h.sp h.basePtr h.source index

theorem hit (page : Page b root) : Lookup.dest (Encode.encoded root 0) = Lookup.hitPC := by
  rw [Lookup.dest,Segment.validPointer page]
  decide +kernel

end M0.Runtime.Metadata.Borrow.Next
