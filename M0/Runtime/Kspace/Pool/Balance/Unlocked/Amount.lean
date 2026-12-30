import M0.Runtime.Kspace.Pool.Balance.Amount

/-! Express the branch test without machine arithmetic. A zero local
balance can stay put only when the per-CPU share is below 16 bytes. -/
namespace M0.Runtime.Kspace.Pool.Balance.Unlocked
open MachCSL

def stable (global cpus amount : Nat) : Prop :=
  let share := global / cpus
  share / 16 ≤ amount ∧ (amount = 0 ∨ amount < share / 2 * 2)

theorem stay_iff (p : Inputs) :
    p.move = none ↔ stable p.total.toNat p.cpus.toNat p.held.toNat := by
  have zero : p.held = 0 ↔ p.held.toNat = 0 :=
    ⟨fun e => e ▸ rfl,fun e => BitVec.eq_of_toNat_eq e⟩
  simp only [Inputs.move,stable,BitVec.le_def,p.lower_nat,p.upper_nat,p.half_nat,p.share_nat,zero]
  split <;> split <;> simp only [reduceCtorEq,true_iff,false_iff] <;> omega

theorem stay_after (p : Inputs) {before spent : PAddr}
    (amount : p.held = before - spent) (enough : spent ≤ before) :
    p.move = none ↔ stable p.total.toNat p.cpus.toNat (before.toNat - spent.toNat) := by
  rw [stay_iff,amount,BitVec.toNat_sub_of_le enough]

end M0.Runtime.Kspace.Pool.Balance.Unlocked
