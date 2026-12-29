import M0.Runtime.Metadata.Borrow.Captured.Live

/-! The initial lookup and every loop back edge reconstruct the same
live registers from captured slots, for either a missing or valid PTE. -/
namespace M0.Runtime.Metadata.Borrow.Next
open MachCSL M0.Early M0.Mapped Pools
open Allocation (Plan Page Fields imageBank metaFrame)
open FrameMeta (metaSP trackedStart)
open Unwind (rootSP)

abbrev Ready := Captured.LoopHeader

variable {s t u : State} {b : BootConfig} {c : Cursors} {i pte : PAddr}

theorem live (h : Ready b c s i) (index : Index.Post s t (trackedStart b) KA.rootPageTable)
    (lookup : Lookup.Post t u (selectedCursor b).tail pte) :
    Captured.Live b c u i := by
  have mem := lookup.mem.trans index.mem
  refine ⟨⟨by rw [mem]; exact h.toSlots,by rw [mem]; exact h.fields,
    by rw [mem]; exact h.untracked,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,lookup.page⟩
  all_goals rw [lookup.regs,index.regs]
  exact h.sp
  exact h.info
  exact h.index
  exact h.allocator
  exact h.window
  exact h.linear
  exact h.one
  exact h.indexMask
  exact h.gp
  · change Index.target (s.regs.get 20) (trackedStart b) = _
    rw [h.index]
  change Index.delta (s.regs.get 20) = _
  rw [h.index]

end M0.Runtime.Metadata.Borrow.Next
