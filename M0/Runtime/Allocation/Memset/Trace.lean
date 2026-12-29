import M0.Runtime.Allocation.Memset.Spec

/-! Record which basic blocks implement the function. The same execution
witness gives a replay on the whole program and a local MachCSL contract
for a caller that has already marked some page-table entries. -/
namespace M0.Runtime.Allocation.Memset
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

inductive Site : PAddr → Prop where
  | length : Site fillStart
  | align : Site (rv_pc% KA.memset [2])
  | prepare : Site (rv_pc% KA.memset [12])
  | spread : Site (rv_pc% KA.memset [16])
  | store : Site loopPC
  | done : Site exitPC
  | exit : Site (rv_pc% KA.memset [29])
  | ret : Site (rv_pc% KA.memset [37])

inductive Trace (bank : RamBank) : PAddr → State → Nat → PAddr → State → Prop where
  | nil {pc s} : Trace bank pc s 0 pc s
  | step {pc s pf t} (site : Site pc) (h : program.step bank pc s = some (pf,t)) :
      Trace bank pc s 1 pf t
  | append {pc s n pm u k pf t} (first : Trace bank pc s n pm u) (rest : Trace bank pm u k pf t) :
      Trace bank pc s (n+k) pf t

variable {bank : RamBank} {pc pf : PAddr} {s t : State} {n : Nat}

theorem Trace.run (h : Trace bank pc s n pf t) :
    program.run bank pc s n = some (pf,t) := by
  induction h with
  | nil => rfl
  | step _ h => rw [Replay.Program.run,h]; rfl
  | append _ _ ih ik => rw [Replay.Program.run_add,ih]; exact ik

theorem Preserves.trans {r u v : RegMap} (h : Preserves r u) (k : Preserves u v) :
    Preserves r v := fun i hi => (k i hi).trans (h i hi)

theorem Preserves.write {r : RegMap} (i : Reg) (v : PAddr)
    (hi : 12 ≤ i.toNat ∧ i.toNat ≤ 16 := by decide) : Preserves r (r.set i v) := by
  intro j hj
  change j.toNat < 12 ∨ 16 < j.toNat at hj
  have different : j ≠ i := by intro eq; subst j; omega
  simp only [RegMap.get,RegMap.set,ite_eq_right different]

namespace Region
variable {a : PAddr} {i : Nat} (p : Region bank a n)
include p

theorem bound : a.toNat + n ≤ 2^39 := p.mapped

theorem length : (BitVec.ofNat 64 n).toNat = n := by
  have := p.bound
  exact Nat.mod_eq_of_lt (by omega)

theorem lowBits : (BitVec.ofNat 64 n).toNat % 8 = 0 := by rw [p.length,p.complete]

theorem directAligned : (direct a).toNat % 8 = 0 := by
  rw [direct_eq (Nat.le_trans (Nat.le_add_right _ _) p.mapped)]
  have := p.aligned
  omega

theorem cell (hi : i ≤ n/8) : (wordAt a i).toNat = a.toNat + 8 * i := by
  have := p.bound
  exact wordAt_eq (by omega)

theorem cover (f : Bytes) (hi : i < n/8) :
    (Span.mk a n f).covers (wordAt a i) 8 = true := by
  simp only [Span.covers,p.cell (Nat.le_of_lt hi),Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem legal (hi : i < n/8) : physical (wordAt (direct a) i) = wordAt a i ∧
    Early.legal (wordAt (direct a) i) 8 bank = true := by
  obtain ⟨bot,top⟩ := p.inside
  have bound := p.mapped
  have align := p.aligned
  have eq := p.cell (Nat.le_of_lt hi)
  rw [show wordAt (direct a) i = direct (wordAt a i) from (direct_add _ _).symm]
  exact linear (by omega) (by omega) ⟨by omega,by omega⟩

theorem end_eq : stop a n = BitVec.ofNat 64 n + direct a := by
  have := p.complete
  rw [stop, wordAt,show 8 * (n/8) = n by omega,BitVec.add_comm]

theorem beforeEnd (hi : i ≤ n / 8) :
    (wordAt (direct a) i).ult (stop a n) = decide (i < n / 8) := by
  have bound := p.bound
  have low := direct_eq (a := a) (by unfold linearLimit; omega)
  rw [BitVec.ult,stop,wordAt_eq (by omega),wordAt_eq (by omega)]
  exact decide_eq_decide.mpr (by omega)

end Region

structure Registers (a : PAddr) (n i : Nat) (r : RegMap) : Prop where
  len : r.get 12 = BitVec.ofNat 64 n
  stop : r.get 13 = Memset.stop a n
  target : r.get 14 = wordAt (direct a) i
  zero : r.get 15 = 0

end M0.Runtime.Allocation.Memset
