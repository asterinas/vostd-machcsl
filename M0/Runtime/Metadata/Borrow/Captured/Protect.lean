import M0.Runtime.Metadata.Borrow.Publish.Preserve
import M0.Runtime.Metadata.Borrow.Preserve

/-! Ordinary memory survives a first borrow outside the preemption
counter, lock, DFS stack and two publication words. Page-table writes
remain in the separate translation resource. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL LeanRV64D M0.Early Allocation
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 450000

def Outside (a : PAddr) (n : Nat) : Prop :=
  apart preemptPA 4 a n ∧
  apart Acquire.lockPA 4 a n ∧
  apart Publish.stackBase Publish.stackBytes a n ∧
  apart Acquire.tagPA 16 a n

instance (a : PAddr) (n : Nat) : Decidable (Outside a n) := by
  unfold Outside
  infer_instance

structure Preserved (m o : Memory) : Prop extends Shape m o where
  keep : ∀ {a n v}, Word m a n v → Outside a n → Word o a n v

variable {u v w y x t : State} {n : BitVec 32} {m o : Memory}

theorem preserved (gp : bootGP u.regs) (updated : Guard.Post n u v)
    (locked : Acquire.Post v w) (root : Root.Post w y)
    (walk : Writeback.Post y x) (published : Publish.Post x t KA.rootPageTable) :
    Preserved u.mem t.mem := by
  have first := updated.writes
  rw [Guard.counter,show u.regs.get 3 = KA.cpuLocal from gp] at first
  have stack := Publish.stackWrites walk
  rw [root.mem] at stack
  refine ⟨((first.toShape.trans locked.writes.toShape).trans stack.toShape).trans
    published.writes.toShape,?_⟩
  intro a k value h sep
  obtain ⟨cpu,lock,frames,table⟩ := sep
  exact published.writes.keep (stack.keep (locked.writes.keep (first.keep h cpu) lock) frames) table

theorem Preserved.read (p : Preserved m o) {a v : PAddr}
    (h : Word m (physical a) 8 v)
    (ok : legal a 8 imageBank = true := by decide +kernel)
    (sep : Outside (physical a) 8 := by decide +kernel) :
    PadIntegral.Read imageBank o a 8 v :=
  ⟨ok,p.keep h sep⟩

end M0.Runtime.Metadata.Borrow.Captured
