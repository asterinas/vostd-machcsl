import M0.Runtime.Metadata.Borrow.Leaf.Proof
import M0.Runtime.Metadata.Borrow.Captured.Advance
import M0.Runtime.Metadata.Borrow.Captured.Pages

/-! Link the leaf call to the live walker, and recover the caller's
stack slots after the two short writes in each frame. -/
namespace M0.Runtime.Metadata.Borrow.Leaf
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Unwind (rootSP)
open PadIntegral (Read)
open Pools FrameMeta

variable {b : BootConfig} {s t : State} {c : Cursors} {bank : RamBank}
    {a pa n word i : PAddr}

theorem afterDescend (live : Captured.Live b c s i) (access : legal (s.regs.get 8) 8 bank = true)
    (addr : physical (s.regs.get 8) = pa)
    (page : Page b (Index.delta i + (selectedCursor b).tail))
    (armed : Report.Word s.mem (KA.highPA KA.isaExtensions+16) 4 2)
    (isa : Report.Word s.mem (KA.highPA KA.isaExtensions+8) 8 word) :
    Ready bank s (Index.delta i + (selectedCursor b).tail) pa (Descriptor.pages b) word :=
  ⟨live.sp,live.space,live.flags,live.pages,by rw [live.delta,live.base],
    Captured.guard page,access,addr,armed,isa⟩

theorem Post.preserved (h : Post s t a n) : Captured.FrameWrites s.mem t.mem := by
  obtain ⟨_,args,spill⟩ := h.trace
  exact ⟨args.toShape.trans spill.toShape,fun old _ field frame =>
    spill.keep (args.keep old field) frame⟩

theorem repeatPC (more : i + 1 ≠ n) : dest i n = Setup.loopPC := by
  exact ite_eq_right (fun eq => more (beq_iff_eq.mp eq))
theorem exitPC (last : i + 1 = n) : dest i n = done := by
  exact ite_eq_left (beq_iff_eq.mpr last)

end M0.Runtime.Metadata.Borrow.Leaf
