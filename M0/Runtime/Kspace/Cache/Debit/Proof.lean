import M0.Runtime.Kspace.Cache.Debit.Spec
import M0.Runtime.Metadata.Steps
import M0.Layout.PcRel

/-! Preserve both return registers across current_racy. For CPU 0
the linked counter is used directly without reading the AP table. -/
namespace M0.Runtime.Kspace.Cache.Debit
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata FrameAllocator
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
open PadIntegral (core move)

def saved (s : State) : State :=
  let r := (s.regs.set 18 (s.regs.get 10)).set 19 (s.regs.get 11)
  ⟨(r.set 1 (PcRel.upper (rv_pc% KA.frameAlloc [135]) Current.entry)).set 1 resumePC,s.mem⟩

def selected (s : State) (bytes : PAddr) :=
  (((s.set 11 0).set 10 (PcRel.upper primaryPC KA.freeCounter)).set 10 KA.freeCounter).set 11 (-bytes)

def restored (s : State) := (s.set 11 (s.regs.get 19)).set 10 (s.regs.get 18)

variable {s t : State} {bytes old : PAddr}

theorem callRun (s : State) :
    Early.run entry s call imageBank = some (Current.entry,saved s) := by
  apply Instruction.link (ops := rv_ops% call) (by kernel_rfl)
  erw [move (s.regs.get 10),move (s.regs.get 11)]
  kernel_rfl

theorem selectRun (id : t.regs.get 10 = 0) (size : t.regs.get 8 = bytes) :
    Early.run resumePC t (test ++ primary) imageBank = some (atomicPC,selected t bytes) := by
  have head : Early.run resumePC (t.set 10 0) test imageBank =
      some (primaryPC,(t.set 10 0).set 11 0) := by kernel_rfl
  have unchanged : t.set 10 0 = t := by
    unfold State.set
    rw [set_known _ _ _ id]
  rw [unchanged] at head
  apply Early.run_chain head
  apply Instruction.link (ops := rv_ops% primary) (by kernel_rfl)
  erw [core 10 (PcRel.upper primaryPC KA.freeCounter),core 10 KA.freeCounter,
    Steps.sub (-bytes) (by change 0#64 - t.regs.get 8 = -bytes; rw [size,BitVec.zero_sub])]
  rfl

theorem restoreRun (s : State) :
    Early.run restorePC s restore imageBank = some (exitPC,restored s) := by
  apply Instruction.link (ops := rv_ops% restore) (by kernel_rfl)
  erw [move (s.regs.get 19),move (s.regs.get 18)]
  rfl

theorem post (ready : Ready s bytes old) (id : Current.Post (saved s) t 0) :
    Post s (restored (Add.counted (selected t bytes) (-bytes) old)) bytes old := by
  have balance : -bytes + old = old - bytes := by rw [BitVec.sub_eq_add_neg,BitVec.add_comm]
  refine ⟨id.keeps 18 (by decide),id.keeps 19 (by decide),?_,?_,?_⟩
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    obtain ⟨h1,h10,h11,h12,h18,h19⟩ := hk
    have reg := id.keeps k (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨h10,h11,h12⟩)
    simp only [saved,RegMap.get,RegMap.set,ite_eq_right h1,ite_eq_right h18,
        ite_eq_right h19] at reg
    simpa only [restored,Add.counted,selected,State.set,RegMap.get,RegMap.set,ite_eq_right h10,
      ite_eq_right h11] using reg
  · change Word (put Feed.counter 8 (-bytes+old) t.mem) _ _ _
    rw [id.mem,balance]
    exact same ⟨_,ready.counter⟩ _
  change Writes s.mem (put Feed.counter 8 (-bytes+old) t.mem) _ _
  rw [id.mem]
  exact Writes.store ..

end M0.Runtime.Kspace.Cache.Debit
