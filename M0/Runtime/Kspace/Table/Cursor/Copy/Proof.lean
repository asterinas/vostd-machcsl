import M0.Runtime.Kspace.Table.Cursor.Copy.Spec
import M0.Runtime.Metadata.Steps

/-! The caller stages three payload words before testing the
discriminant. These stores cannot affect the cursor being copied. -/
namespace M0.Runtime.Kspace.Table.Cursor.Copy
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s t u : State} {d : Nat} {v w x y limit : PAddr}
open PadIntegral (core branch literal)

variable (c : Call)

def loaded (c : Call) (s : State) (v w x y : PAddr) :=
  ((((s.set c.tag v).set 10 w).set 11 x).set 12 y).set 13 2

def staged (c : Call) (s : State) (d : Nat) (v w x y : PAddr) : State :=
  ⟨(loaded c s v w x y).regs,install s.mem (staging d w x y)⟩

def result (c : Call) (s : State) (d : Nat) : State :=
  let t := ((s.set 11 (Stack.addr d + 240)).set 10 (Stack.addr d + 80)).set 12 80
  (t.set 1 (PcRel.upper c.callPC exitPC)).set 1 c.returnPC

theorem area (room : Room d) : Slots.Area d 160 24 slots := by
  have := room.upper
  exact Slots.area _ _ _ _ room.aligned (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem Ready.store (h : Ready s d v w x y) : CanStore s.mem (staging d w x y) :=
  StackStores.ready _ h.space (area h.room).ready

theorem loadRun (h : Ready s d v w x y) :
    Early.run c.entry s c.load imageBank = some (c.savePC,loaded c s v w x y) := by
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (Call.load .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (Call.load .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (Call.load .kernel)) (by kernel_rfl)
  all_goals
    erw [PadIntegral.load (op := .ld) h.tag (by exact congrArg (· + 208) h.stack),
      PadIntegral.load (op := .ld) h.first (by exact congrArg (· + 216) h.stack),
      PadIntegral.load (op := .ld) h.second (by exact congrArg (· + 224) h.stack),
      PadIntegral.load (op := .ld) h.third (by exact congrArg (· + 232) h.stack),literal 2]
    rfl

theorem saveRun (h : Ready s d v w x y) :
    Early.run c.savePC (loaded c s v w x y) c.save imageBank = some (c.testPC,staged c s d v w x y) := by
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (Call.save .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (Call.save .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (Call.save .kernel)) (by kernel_rfl)
  all_goals
    erw [Segment.save h.store (by exact congrArg (· + 160) h.stack),
      Segment.save h.store.tail (by exact congrArg (· + 168) h.stack),
      Segment.save h.store.tail.tail (by exact congrArg (· + 176) h.stack)]
    rfl

theorem testRun (h : Ready s d v w x y) :
    Early.run c.testPC (staged c s d v w x y) c.test imageBank = some (c.argsPC,staged c s d v w x y) := by
  have ok : bcond .BEQ v 2 = false := by simp [bcond]; exact h.success
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (Call.test .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (Call.test .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (Call.test .kernel)) (by kernel_rfl)
  case linear =>
    erw [branch (dest := Call.linear.failure) false (by decide +kernel) (by exact ok) (by kernel_rfl)]
    rfl
  case descriptors =>
    erw [branch (dest := Call.descriptors.failure) false (by decide +kernel) (by exact ok) (by kernel_rfl)]
    rfl
  case kernel =>
    erw [branch (dest := Call.kernel.failure) false (by decide +kernel) (by exact ok) (by kernel_rfl)]
    rfl

theorem argsRun (stack : s.regs.get 2 = Stack.addr d) :
    Early.run c.argsPC s c.args imageBank = some (exitPC,result c s d) := by
  cases c
  case' linear => apply Instruction.link (ops := rv_ops% (Call.args .linear)) (by kernel_rfl)
  case' descriptors => apply Instruction.link (ops := rv_ops% (Call.args .descriptors)) (by kernel_rfl)
  case' kernel => apply Instruction.link (ops := rv_ops% (Call.args .kernel)) (by kernel_rfl)
  all_goals
    erw [Steps.addi (Stack.addr d + 240) (by exact congrArg (· + 240) stack),
      Steps.addi (Stack.addr d + 80) (by exact congrArg (· + 80) stack),literal 80]
  case linear =>
    erw [core 1 (PcRel.upper Call.linear.callPC exitPC)]
    kernel_rfl
  case descriptors =>
    erw [core 1 (PcRel.upper Call.descriptors.callPC exitPC)]
    kernel_rfl
  case kernel =>
    erw [core 1 (PcRel.upper Call.kernel.callPC exitPC)]
    kernel_rfl

theorem execute (h : Ready s d v w x y) :
    Early.run c.entry s c.sites imageBank = some (exitPC,result c (staged c s d v w x y) d) :=
  Early.run_chain (Early.run_chain (Early.run_chain (loadRun c h) (saveRun c h)) (testRun c h))
    (argsRun c (s := staged c s d v w x y) (by cases c <;> exact h.stack))

theorem post (h : Ready s d v w x y) : PostAt c s (result c (staged c s d v w x y) d) d v w x y := by
  have layout := area h.room
  have edits : Writes s.mem (install s.mem (staging d w x y)) (physical (Stack.addr d + 160)) 24 :=
    StackStores.footprint _ _ _ _ layout.bounds
  have sep : ((staging d w x y).map Prod.fst).Pairwise Borrow.disjoint := layout.apart
  refine ⟨by cases c <;> exact h.stack,rfl,rfl,rfl,rfl,by cases c <;> rfl,?_,StackStores.read h.store sep 0 _ _,
    StackStores.read h.store sep 1 _ _,StackStores.read h.store sep 2 _ _,
    fun ok => edits.has (h.space ok),edits⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨i,j,a,b,c,e⟩ := hk
  simp only [result,staged,loaded,State.set,RegMap.get,RegMap.set,
    ite_eq_right i,ite_eq_right j,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right e]

end M0.Runtime.Kspace.Table.Cursor.Copy
