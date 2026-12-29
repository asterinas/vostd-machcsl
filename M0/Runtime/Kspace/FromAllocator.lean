import M0.Runtime.FrameAllocator.Drain.Trace
import M0.Runtime.Kspace.Record.Spec

/-! The last scheduled job returns the stack slots, the CPU-local pointer
and the logging resources needed by the kernel page-table constructor. -/
namespace M0.Runtime.FrameAllocator.Drain
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Pools
open Schedule (Job)
open Advance (schedule)
open Lists (Model)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

structure Returned (img : Image) (t : State) : Prop where
  ready : Kspace.Record.Ready t
  live : Service img t.mem
  gp : t.regs.get 3 = KA.cpuLocal

theorem Trace.kspace {b : BootConfig} {img : Image} {c : Cursors} {r : RegMap}
    {x : Job} {xs : List Job} {model : Model} {s t : State} {pool : FreeRAM}
    (h : Trace b img c r x xs model s t) (p : Plan b) (supply : Captured.Supply b c pool)
    (ready : Ready b img c r x xs model s) (suffix : (x::xs) <:+ schedule b c) :
    Returned img t := by
  induction h with
  | last step =>
    have live := ready.serviceAfter step
    refine ⟨⟨(step.done rfl 2 (by decide)).trans step.stack,fun x hx => ⟨_,step.saved x hx⟩,?_,
      step.input.space,live.level⟩,live,step.gp⟩
    intro x hx _
    have regs : Caller.callee.all (fun y =>
        decide (y.1 ∈ [1,2,8,9,18,19,20,21,22,23,24,25,26,27])) = true := by decide +kernel
    rw [step.done rfl _ (of_decide_eq_true (List.all_eq_true.mp regs x hx))]
    exact step.saved x hx
  | more step charge _ ih =>
    exact ih (again p supply suffix ready step charge) ((List.suffix_cons ..).trans suffix)

end M0.Runtime.FrameAllocator.Drain
