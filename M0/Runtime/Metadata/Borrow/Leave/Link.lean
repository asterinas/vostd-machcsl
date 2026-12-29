import M0.Runtime.Metadata.Borrow.Leave.Proof
import M0.Runtime.Metadata.Borrow.Next.Spec
import M0.Runtime.Metadata.Borrow.Resume.Link

/-! Recover all thirteen spilled registers, the lock and the incremented
preemption count from the original call and the loop's write footprint.
No new initial memory or register fact is required at the return. -/
namespace M0.Runtime.Metadata.Borrow.Leave
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open PadIntegral (Read)
open Report (Word)
open FrameMeta (metaSP)
open Unwind (rootSP)
open Pools

set_option maxRecDepth 65536
set_option maxHeartbeats 1850000

variable {b : BootConfig} {s u v w y x t z q : State} {c : Cursors}
    {n : BitVec 32} {i : PAddr}

private theorem prior (called : Borrow.Post s u) (updated : Guard.Post n u v)
    (locked : Acquire.Post v w) (root : Root.Post w y) (walk : Writeback.Post y x)
    (published : Publish.Post x t KA.rootPageTable) (args : Captured.Args b t) :
    s.regs.get 2 = metaSP ∧ bootGP u.regs := by
  have sp := args.sp
  have gp := args.gp
  unfold bootGP at gp
  rw [published.regs] at gp sp
  change x.regs.get 2 = _ at sp
  change x.regs.get 3 = _ at gp
  rw [walk.sp,root.regs,locked.regs,updated.regs,called.regs] at sp
  rw [walk.gp,root.regs,locked.regs,updated.regs] at gp
  refine ⟨?_,gp⟩
  change s.regs.get 2 + (-224) = metaSP + (-224) at sp
  have eq := congrArg (fun addr : PAddr => addr - (-224)) sp
  simp only [BitVec.add_sub_cancel] at eq
  exact eq

private theorem spills (calledUp : Borrow.Post s u) (sp : s.regs.get 2 = metaSP)
    (keep : Captured.Preserved u.mem t.mem)
    (first : Writes t.mem z.mem (physical (rootSP+8)) 96)
    (rest : Captured.FrameWrites z.mem q.mem) :
    Saved s.regs q.mem := by
  have checked : callee.all (fun k =>
      let va := rootSP+k.2.signExtend 64
      let pa := physical va
      decide (k.1 ≠ 2 ∧ legal va 8 imageBank = true ∧ Captured.Outside pa 8 ∧
        apart (physical (rootSP+8)) 96 pa 8 ∧ apart Report.alloc 64 pa 8 ∧
        apart (physical (rootSP+104)) 16 pa 8 ∧ apart (physical (rootSP+(-16))) 16 pa 8))
      = true := by decide +kernel
  intro item hi
  obtain ⟨ne,ok,sep,header,pool,field,spill⟩ :=
    of_decide_eq_true (List.all_eq_true.mp checked item hi)
  have old := calledUp.saved
    ((pushed s.regs).get 2 + item.2.signExtend 64,(pushed s.regs).get item.1)
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hi)))
  have ptr : (pushed s.regs).get 2 = rootSP :=
    congrArg (fun p : PAddr => p + (-224)) sp
  have val : (pushed s.regs).get item.1 = (called s.regs).get item.1 := by
    simp only [pushed,RegMap.get,RegMap.set,ite_eq_right ne]
  dsimp only at old
  rw [ptr,val] at old
  exact ⟨ok,rest.keep (first.keep (keep.keep old sep) header) pool field spill⟩

theorem ready (called : Borrow.Post s u) (updated : Guard.Post n u v)
    (locked : Acquire.Post v w) (root : Root.Post w y) (walk : Writeback.Post y x)
    (published : Publish.Post x t KA.rootPageTable) (args : Captured.Args b t)
    (resumed : Resume.Post b t z) (wrote : Captured.FrameWrites z.mem q.mem)
    (finalState : Next.Ready b c q i) : Ready s.regs n q := by
  obtain ⟨sp,gp⟩ := prior called updated locked root walk published args
  have keep := Captured.preserved gp updated locked root walk published
  have first := resumed.footprint args
  have frames := Publish.stackWrites walk
  rw [root.mem] at frames
  have count := updated.updated
  rw [Guard.counter,show u.regs.get 3 = KA.cpuLocal from gp] at count
  have previous : Word t.mem preemptPA 4 (n+1) :=
    published.writes.keep (frames.keep (locked.writes.keep count (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)
  refine ⟨sp,finalState.sp,finalState.gp,finalState.table,?_,?_,
    spills called sp keep first wrote⟩
  · exact wrote.word (first.keep published.held (by decide +kernel))
  exact wrote.word (first.keep previous (by decide +kernel))

end M0.Runtime.Metadata.Borrow.Leave
