import M0.Runtime.FrameAllocator.Feed.Body
import M0.Runtime.FrameAllocator.Feed.Dispatch

/-! The log branch is taken for every range reaching this point in
the linked kernel. Preserve all five iterator words and the range. -/
namespace M0.Runtime.FrameAllocator.Feed
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Take (stack)
open Report (Word)
open PadIntegral (Read)
open M0.Early.Instruction (execute)

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

namespace Log

theorem run {s : State} {lo hi : PAddr} (h : Ready s lo hi) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s t lo hi := by
  obtain ⟨m,saveRun,saved⟩ := saveRun h
  have space : Walk.StackSpace m := fun slot => saved.shape.has (h.space slot)
  obtain ⟨wrote,head⟩ := headRun (r := checked s.regs) space h.sp rfl
  have tail := bodyRun (m := header m) (r := prepared (checked s.regs))
    (fun slot => head.writes.has (space slot)) h.sp rfl
  have pre := Early.run_chain (Early.run_chain saveRun (testRun h saved)) wrote
  obtain ⟨savedWords,record,edits⟩ := stores s lo hi saved space head
  refine ⟨_,Early.run_chain pre tail,h.sp,rfl,rfl,?_,fun slot => edits.has (space slot),
    savedWords,record,saved.shape.trans edits.toShape,?_⟩
  · intro k diff
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at diff
    obtain ⟨a,b,c,d,e⟩ := diff
    simp only [result,prepared,checked,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,
      ite_eq_right c,ite_eq_right d,ite_eq_right e]
  intro a k v old p q r w
  have newer : Writes m (install (header m) payload) (physical (stack+0x170)) 104 :=
    edits.widen (by decide +kernel) (by decide +kernel)
  exact newer.keep (saved.keep old p q r w) w

end Log
end M0.Runtime.FrameAllocator.Feed
