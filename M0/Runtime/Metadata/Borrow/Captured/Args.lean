import M0.Runtime.Metadata.Borrow.Captured.Protect
import M0.Runtime.Metadata.Borrow.Captured.GlobalPointer
import M0.Runtime.Metadata.Borrow.Captured.Pool
import M0.Runtime.Metadata.Borrow.Capture.Spec
import Batteries.Tactic.OpenPrivate

/-! Recover both pointers and pointees in the closure built by the
descriptor caller. The count is computed from the visible RAM, and
the descriptor base reflects the allocator's actual branch. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL LeanRV64D M0.Early Allocation
open FrameMeta (metaSP trackedStart)
open PadIntegral (Read)
open Report (Word)
open Node (frame)
open private slots location from M0.Runtime.Metadata.Borrow.Entry

set_option maxRecDepth 65536
set_option maxHeartbeats 800000

structure Args (b : BootConfig) (s : State) : Prop where
  ready : Capture.Ready s (metaSP+24) (Descriptor.pages b)
  positive : Descriptor.pages b ≠ 0
  sp : s.regs.get 2 = Unwind.rootSP
  env : s.regs.get 8 = metaSP+88
  root : s.regs.get 9 = KA.rootPageTable
  table : s.regs.get 18 = Acquire.table
  space : Walk.StackSpace s.mem
  basePtr : Read imageBank s.mem (metaSP+96) 8 (metaSP+32)
  startPtr : Read imageBank s.mem (metaSP+104) 8 (metaSP+16)
  base : Read imageBank s.mem (metaSP+32) 8 (selectedCursor b).tail
  start : Read imageBank s.mem (metaSP+16) 8 (trackedStart b)
  pool : Pool b s.mem
  gp : bootGP s.regs

variable {b : BootConfig} {s u v w y x t : State} {m : Memory} {q : RegMap}
    {ys xs : Bytes} {n : BitVec 32}

theorem pagesPositive (valid : b.Valid) : Descriptor.pages b ≠ 0 := by
  have count := (Descriptor.sizes valid).2.2.1
  have pos := (FrameMeta.countBounds valid).1
  intro zero
  rw [zero] at count
  exact Nat.ne_of_gt pos count.symm

private theorem startWord (h : Borrow.Post s u) (sp : s.regs.get 2 = metaSP)
    (start : Word s.mem (Report.metaPA+16) 8 (trackedStart b)) :
    Word u.mem (physical (metaSP+16)) 8 (trackedStart b) := by
  rw [show physical (metaSP+16) = Report.metaPA+16 by decide +kernel]
  apply h.keep start
  have sep : slots.all (fun a => decide (apart (physical a) 8 (Report.metaPA+16) 8)) = true :=
    by decide +kernel
  intro item hi
  apply of_decide_eq_true
  apply List.all_eq_true.mp sep item.1
  rw [← location sp]
  exact List.mem_map_of_mem hi

private theorem copied (h : Borrow.Post s u) (sp : s.regs.get 2 = metaSP)
    (pages : s.regs.get 9 = Descriptor.pages b) (base : s.regs.get 11 = (selectedCursor b).tail) :
    Word u.mem (physical (metaSP+24)) 8 (Descriptor.pages b) ∧
    Word u.mem (physical (metaSP+32)) 8 (selectedCursor b).tail ∧
    Word u.mem (physical (metaSP+88)) 8 (metaSP+24) ∧
    Word u.mem (physical (metaSP+96)) 8 (metaSP+32) ∧
    Word u.mem (physical (metaSP+104)) 8 (metaSP+16) := by
  rw [← sp,← pages,← base]
  have slot (a v : PAddr) (hit : (a,v) ∈ writes s.regs) :
      Word u.mem (physical a) 8 v := h.saved (a,v) hit
  exact ⟨slot _ _ (List.mem_of_getElem? (i := 0) rfl),
    slot _ _ (List.mem_of_getElem? (i := 1) rfl),
    slot _ _ (List.mem_of_getElem? (i := 2) rfl),
    slot _ _ (List.mem_of_getElem? (i := 3) rfl),
    slot _ _ (List.mem_of_getElem? (i := 4) rfl)⟩

theorem afterPublish (p : Plan b) (resume : Descriptor.Resume b (frame q ys m))
    (gp : bootGP (frame q ys m).regs) (post : Descriptor.Done b (frame q ys m) xs s)
    (called : Borrow.Post s u) (updated : Guard.Post n u v) (cells : FirstCells v.mem)
    (locked : Acquire.Post v w)
    (root : Root.Post w y) (walk : Writeback.Post y x)
    (available : Publish.Ready x KA.rootPageTable) (published : Publish.Post x t KA.rootPageTable) :
    Args b t := by
  have base : bootGP u.regs := by
    unfold bootGP
    rw [called.regs]
    exact post.gp.trans gp
  have keep := preserved base updated locked root walk published
  obtain ⟨count,addr,head,basePtr,startPtr⟩ := copied called post.stack post.pages post.physical
  have start := startWord called post.stack (stackAtExit p resume post).2
  have sp : t.regs.get 2 = Unwind.rootSP := by
    rw [published.regs]
    exact walk.sp.trans (Walk.rootStack post called updated locked root).1
  have env : t.regs.get 8 = metaSP+88 := by
    rw [published.regs]
    refine (walk.saved (8,80) (by decide +kernel)).trans ?_
    rw [root.regs,locked.regs,updated.regs,called.regs]
    change s.regs.get 2 + 88 = _
    rw [post.stack]
  have space : Walk.StackSpace t.mem := fun h => published.writes.has (walk.space h)
  refine ⟨⟨?_,keep.read count,?_,?_⟩,pagesPositive p.valid,sp,env,?_,?_,space,
    keep.read basePtr,keep.read startPtr,keep.read addr,keep.read start,
    Pool.afterPublish base post called updated cells locked root walk published,?_⟩
  · rw [env]
    exact keep.read head
  · rw [sp]
    decide +kernel
  · rw [sp]
    exact space (by decide +kernel)
  · rw [published.regs]
    exact available.root
  · rw [published.regs]
    exact available.table
  unfold bootGP
  rw [published.regs]
  change x.regs.get 3 = _
  rw [walk.gp,root.regs,locked.regs,updated.regs]
  exact base

end M0.Runtime.Metadata.Borrow.Captured
