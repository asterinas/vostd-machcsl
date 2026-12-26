import M0.Runtime.LinkedProgram

/-! Values used in the linked device-tree string routines. A relative
address is interpreted at an arbitrary aligned virtual base. Register
variables preserve unknown incoming words without assuming their values. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

structure Env where
  base : PAddr
  regs : RegMap
  aligned : base.toNat % 8 = 0
  positive : 0 < base.toNat
  below : base.toNat + 2^32 ≤ 2^64

inductive Value where
  | lit (x : PAddr)
  | ptr (off : PAddr)
  | reg (id : Reg)
  deriving Inhabited, DecidableEq

namespace Value

def eval (e : Env) : Value → PAddr
  | .lit x => x
  | .ptr i => e.base + i
  | .reg d => e.regs d

theorem nonzero (e : Env) (k : PAddr) (bound : k.toNat < 2^32) : e.base + k ≠ 0 := by
  intro eq
  have h := congrArg BitVec.toNat eq
  have := e.positive
  have := e.below
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)] at h
  change e.base.toNat + k.toNat = 0 at h
  omega

theorem low (v : PAddr) : v &&& (-8) = v - BitVec.ofNat 64 (v.toNat % 8) := by
  have shift : v &&& (-8 : PAddr) = (v >>> 3) <<< 3 := by
    rw [show (-8 : PAddr) = BitVec.allOnes 64 <<< 3 by decide]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_allOnes]
    by_cases h : i < 3
    · simp [h]
    simp [h,hi,show i-3 < 64 by omega,show 3 + (i-3) = i by omega]
  rw [shift]
  have k : (BitVec.ofNat 64 (v.toNat % 8)).toNat = v.toNat % 8 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (v.toNat % 8)).toNat ≤ v.toNat; rw [k]; exact Nat.mod_le ..), k,
    BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  have := v.isLt
  omega

theorem align (e : Env) (v : PAddr) :
    (e.base + v) &&& (-8) = e.base + (v &&& (-8)) := by
  have h : (e.base + v).toNat % 8 = v.toNat % 8 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod, e.aligned, Nat.zero_add, Nat.mod_mod]
  rw [low,low,h,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]

def add : Value → Value → Option Value
  | .lit x,.lit y => some (.lit (x+y))
  | .ptr x,.lit y => some (.ptr (x+y))
  | .lit x,.ptr y => some (.ptr (x+y))
  | .reg d,.lit x | .lit x,.reg d => if x = 0 then some (.reg d) else none
  | _,_ => none

def sub : Value → Value → Option Value
  | .lit x,.lit y => some (.lit (x-y))
  | .ptr x,.lit y => some (.ptr (x-y))
  | .ptr x,.ptr y => some (.lit (x-y))
  | _,_ => none

def band : Value → Value → Option Value
  | .lit x,.lit y => some (.lit (x &&& y))
  | .lit x,.ptr y => if x = BitVec.allOnes 64 then some (.ptr y) else none
  | .ptr x,.lit y => if y = -8 then some (.ptr (x &&& y)) else none
  | _,_ => none

def test (op : bop) : Value → Value → Option Bool
  | .lit x,.lit y => some (bcond op x y)
  | .ptr x,.ptr y =>
    match op with
    | .BEQ | .BNE => some (bcond op x y)
    | _ => none
  | .ptr x,.lit y =>
    if x.toNat < 2^32 ∧ y = 0 then
      match op with
      | .BEQ => some false
      | .BNE => some true
      | _ => none
    else none
  | _,_ => none

variable (e : Env) {x y z : Value}

theorem add_eq (h : add x y = some z) : x.eval e + y.eval e = z.eval e := by
  cases x <;> cases y <;> simp [add] at h
  · subst z; rfl
  · rename_i a b
    subst z
    change a + (e.base + b) = e.base + (a+b)
    rw [← BitVec.add_assoc,BitVec.add_comm a,BitVec.add_assoc]
  · obtain ⟨rfl,rfl⟩ := h
    simp [eval]
  · subst z; exact BitVec.add_assoc ..
  · obtain ⟨rfl,rfl⟩ := h
    simp [eval]

theorem sub_eq (h : sub x y = some z) : x.eval e - y.eval e = z.eval e := by
  cases x <;> cases y <;> simp [sub] at h <;> subst_vars <;> simp only [eval]
  · rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rename_i a b
    rw [BitVec.sub_eq_iff_eq_add,BitVec.add_comm (a-b),BitVec.add_assoc,BitVec.add_comm b,
      BitVec.sub_add_cancel]

theorem band_eq (h : band x y = some z) : x.eval e &&& y.eval e = z.eval e := by
  cases x <;> cases y <;> simp only [band,Option.some.injEq,reduceCtorEq] at h
  all_goals try contradiction
  · subst z; rfl
  · split at h
    · subst_vars
      cases h
      simp only [eval]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_allOnes,hi,decide_true,Bool.true_and]
    cases h
  split at h
  · subst_vars
    cases h
    exact align e _
  contradiction

theorem test_eq {op : bop} {v : Bool} (h : test op x y = some v) :
    bcond op (eval e x) (eval e y) = v := by
  cases x <;> cases y <;> simp only [test,reduceCtorEq,Option.some.injEq] at h
  all_goals try contradiction
  · exact h
  · split at h
    · rename_i a
      obtain ⟨lt,rfl⟩ := a
      cases op <;> simp only [Option.some.injEq,reduceCtorEq] at h <;> try contradiction
      · subst v; exact beq_eq_false_iff_ne.mpr (nonzero e _ lt)
      · subst v; exact bne_iff_ne.mpr (nonzero e _ lt)
    contradiction
  cases op <;> simp only [Option.some.injEq,reduceCtorEq] at h <;> try contradiction
  all_goals subst v; rw [Bool.eq_iff_iff]; simp [bcond,eval]

end Value

end M0.Runtime.Reloc
