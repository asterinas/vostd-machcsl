import M0.Runtime.Metadata.Borrow.Mapping.Outcome

/-! The budget is exact. A completed loop consumes one allocator
page for each distinct missing table and no pages on a hit. -/
namespace M0.Runtime.Metadata.Borrow.Mapping
open MachCSL Pools Allocation Captured Cursors

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {n : Nat}

theorem moved (supply : Supply b c r) (done : endpoint c n Leaf.done = Leaf.done) :
    n * 4096 ≤ directBytes c ∧ Progress c (advance c n) (n*4096) := by
  induction n generalizing c r with
  | zero => exact ⟨Nat.zero_le _,Progress.refl c⟩
  | succ n ih =>
    cases h : Grow.child c with
    | none =>
      rw [endpoint_stop supply h,Allocate.dest,Commit.dest] at done
      split at done
      · exact False.elim ((by decide +kernel : Commit.memsetPC ≠ Leaf.done) done)
      exact False.elim ((by decide +kernel : Commit.panicPC ≠ Leaf.done) done)
    | some a =>
      rw [endpoint_step supply h] at done
      obtain ⟨hit,mapped⟩ := Grow.child_eq.mp h
      obtain ⟨left,progress⟩ := ih (supply.next hit) done
      have paid := supply.spent hit mapped
      have step := (supply.valid.step Supply.pageSize).2.2
      simp only [Event.bytes,hit,Option.isSome_some,ite_true] at step
      rw [advance,Nat.succ_mul,Nat.add_comm]
      exact ⟨by omega,step.trans progress⟩

theorem exactBudget (supply : Supply b (afterMetadata b) r) :
    dest b = Leaf.done ↔ Enough b :=
  ⟨fun h => (moved supply (n := demand b) h).1,fun h => endpoint_full h⟩

theorem consumed (supply : Supply b (afterMetadata b) r) (done : dest b = Leaf.done) :
    Progress (afterMetadata b) (remaining b) (demand b * 4096) :=
  (moved supply (n := demand b) done).2

end M0.Runtime.Metadata.Borrow.Mapping
