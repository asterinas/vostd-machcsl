import M0.Runtime.Metadata.Borrow.Next.Core
import M0.Runtime.Metadata.Borrow.Index.Link

/-! Build the loop invariant from the real closure and the saved values
in the caller frame. The root lookup changes only registers. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL M0.Early Pools
open Allocation (imageBank)
open PadIntegral (Read)
open Unwind (rootSP)
open FrameMeta (metaSP trackedStart)

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {b : BootConfig} {s t u v w : State}

private theorem countSaved (sp : t.regs.get 2 = rootSP)
    (captured : Capture.Post s t (Descriptor.pages b))
    (setup : Setup.Post t u (metaSP+32) (metaSP+16)) :
    Read imageBank u.mem (rootSP+48) 8 (Descriptor.pages b) := by
  have word := captured.saved
  rw [sp] at word
  refine ⟨word.1,setup.keep word.2 ?_⟩
  rw [sp]
  have checked : (Setup.locations rootSP).all (fun p => decide
      (apart (physical p) 8 (physical (rootSP+48)) 8)) = true := by decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp checked p hp)

theorem Slots.initial (args : Args b s) (captured : Capture.Post s t (Descriptor.pages b))
    (setup : Setup.Post t u (metaSP+32) (metaSP+16)) : Slots b u.mem := by
  have sp : t.regs.get 2 = rootSP := by rw [captured.regs]; exact args.sp
  have table : t.regs.get 18 = Acquire.table := by rw [captured.regs]; exact args.table
  have root : t.regs.get 9 = KA.rootPageTable := by rw [captured.regs]; exact args.root
  have read (addr x : PAddr) (j : Nat)
      (hit : (Setup.writes t.regs (metaSP+32) (metaSP+16))[j]? = some (addr,x)) :
      Read imageBank u.mem addr 8 x := setup.saved (addr,x) (List.mem_of_getElem? hit)
  refine ⟨fun h => setup.shape.has (captured.writes.has (args.space h)),?_,?_,
    countSaved sp captured setup,?_,?_,?_,?_,?_,?_,
    Index.untouched args.sp args.start captured setup,
    Index.untouched args.sp args.base captured setup⟩
  · rw [← sp,← table]
    exact read _ _ 0 rfl
  · rw [← sp]
    exact read _ _ 9 rfl
  · rw [← sp,← root]
    exact read _ _ 6 rfl
  · rw [← sp]
    exact read _ _ 5 rfl
  · rw [← sp]
    exact read _ _ 4 rfl
  · rw [← sp]
    exact read _ _ 10 rfl
  · rw [← sp]
    exact read _ _ 1 rfl
  rw [← sp]
  exact read _ _ 3 rfl

theorem Live.initial (args : Args b s) (captured : Capture.Post s t (Descriptor.pages b))
    (setup : Setup.Post t u (metaSP+32) (metaSP+16))
    (index : Index.Post u v (trackedStart b) KA.rootPageTable)
    (lookup : Lookup.Post v w (selectedCursor b).tail 0) :
    Live b (Cursors.afterMetadata b) w 0 := by
  have pool := args.afterSetup captured setup
  refine Next.live ⟨Slots.initial args captured setup,pool.fields,pool.tracking,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ index lookup
  · rw [setup.regs,captured.regs]
    exact args.sp
  all_goals rw [setup.regs]
  all_goals first | rfl | rw [captured.regs]; exact args.gp

end M0.Runtime.Metadata.Borrow.Captured
