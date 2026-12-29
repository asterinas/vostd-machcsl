import M0.Runtime.Metadata.Borrow.Captured.Demand

/-! Remaining capacity before each of the three potential allocations
in a descriptor iteration. A hit costs nothing. A miss consumes one
mapped page and produces exactly the budget of the next stage. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL Pools Allocation Demand

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {i k : Nat}

def CanTake (c : Cursors) (nextStage : Cursors → Prop) : Prop :=
  ∃ a, (c.step 4096).1 = some a ∧ a.toNat + 4096 ≤ linearLimit ∧ nextStage (c.step 4096).2

theorem Supply.consume_iff (supply : Supply b c r) :
    Room c (k+1) ↔ CanTake c (fun nextPool => Room nextPool k) := by
  unfold Room CanTake
  constructor
  · intro enough
    obtain ⟨a,hit,mapped⟩ := supply.one.mpr (by omega)
    have paid := supply.spent hit mapped
    rw [← paid,Nat.succ_mul] at enough
    exact ⟨a,hit,mapped,Nat.le_of_add_le_add_right enough⟩
  rintro ⟨a,hit,mapped,remaining⟩
  have paid := supply.spent hit mapped
  rw [← paid,Nat.succ_mul]
  exact Nat.add_le_add_right remaining _

theorem Supply.consume (supply : Supply b c r) (enough : Room c (k+1)) :
    CanTake c (fun nextPool => Room nextPool k) :=
  supply.consume_iff.mp enough

namespace Demand

theorem rootHit (hi : i < total b) (old : ¬root i) :
    rootRoom b i c ↔ middleRoom b i c := by
  rw [rootRoom,rootLeft_eq hi,ite_eq_right old,Nat.zero_add]

theorem middleHit (old : ¬middle b i) :
    middleRoom b i c ↔ lastRoom b i c := by
  rw [middleRoom,middleLeft,ite_eq_right old,Nat.zero_add]

theorem lastHit (old : ¬last b i) :
    lastRoom b i c ↔ rootRoom b (i+1) c := by
  rw [lastRoom,lastLeft,ite_eq_right old,Nat.zero_add]

theorem rootMiss (supply : Supply b c r) (hi : i < total b) (fresh : root i) :
    rootRoom b i c ↔ CanTake c (middleRoom b i) := by
  rw [rootRoom,rootLeft_eq hi,ite_eq_left fresh,Nat.add_comm]
  exact supply.consume_iff

theorem middleMiss (supply : Supply b c r) (fresh : middle b i) :
    middleRoom b i c ↔ CanTake c (lastRoom b i) := by
  rw [middleRoom,middleLeft,ite_eq_left fresh,Nat.add_comm]
  exact supply.consume_iff

theorem lastMiss (supply : Supply b c r) (fresh : last b i) :
    lastRoom b i c ↔ CanTake c (rootRoom b (i+1)) := by
  rw [lastRoom,lastLeft,ite_eq_left fresh,Nat.add_comm]
  exact supply.consume_iff

/-- Exact capacity test for all one-page requests remaining after a
prefix of descriptor pages. It does not require a single low pool. -/
theorem remaining (supply : Supply b c r) (i : Nat) :
    rootRoom b i c ↔ ∀ e ∈ (c.run (List.replicate (rootLeft b i) 4096)).1, Direct e :=
  (supply.directPages _).symm

theorem done (b : BootConfig) (c : Cursors) : rootRoom b (total b) c := by
  simp [rootRoom,rootLeft,Room]

end Demand
end M0.Runtime.Metadata.Borrow.Captured
