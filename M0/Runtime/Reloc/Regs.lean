import M0.Runtime.Reloc.Value

/-! Sparse symbolic registers. Reads of x0 are independent of its
backing map entry, including when the entry was supplied by the caller. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace Value

/-- Normalize known words at the producer. This keeps a long sequence of
logical updates from building one deeply nested bit-vector expression. -/
def force {α : Type} (x : Value) (f : Value → α) : α :=
  match x with
  | .lit v => withWord v fun y => f (.lit y)
  | .ptr k => withWord k fun y => f (.ptr y)
  | .reg d => f (.reg d)

theorem force_eq {α : Type} (x : Value) (f : Value → α) : x.force f = f x := by
  cases x <;> simp only [force,withWord_eq]

def unary (f : PAddr → PAddr) : Value → Option Value
  | .lit x => some (.lit (f x))
  | _ => none

def binary (f : PAddr → PAddr → PAddr) : Value → Value → Option Value
  | .lit x,.lit y => some (.lit (f x y))
  | _,_ => none

def sltu : Value → Value → Option Value
  | .lit x,.lit y => some (.lit (if x.ult y then 1 else 0))
  | .lit x,.ptr k => if x = 0 ∧ k.toNat < 2^32 then some (.lit 1) else none
  -- SEQZ is SLTIU with immediate 1. A relocated DTB pointer cannot be zero.
  | .ptr k,.lit y => if y = 1 ∧ k.toNat < 2^32 then some (.lit 0) else none
  | _,_ => none

def literal : Value → Option PAddr
  | .lit x => some x
  | _ => none

variable (e : Env) {x y z : Value}

theorem unary_eq (f : PAddr → PAddr) (h : unary f x = some z) :
    f (x.eval e) = z.eval e := by
  cases x <;> simp [unary] at h
  subst z; rfl

theorem binary_eq (f : PAddr → PAddr → PAddr) (h : binary f x y = some z) :
    f (x.eval e) (y.eval e) = z.eval e := by
  cases x <;> cases y <;> simp [binary] at h
  subst z; rfl

theorem sltu_eq (h : sltu x y = some z) :
    (if (x.eval e).ult (y.eval e) then 1 else 0 : PAddr) = z.eval e := by
  cases x <;> cases y <;> simp [sltu] at h
  · subst z; rfl
  all_goals
    obtain ⟨⟨rfl,bound⟩,rfl⟩ := h
    rename_i k
    have pos : 0 < (e.base + k).toNat :=
      Nat.pos_of_ne_zero fun eq => nonzero e k bound (BitVec.eq_of_toNat_eq eq)
    simp only [eval,BitVec.ult_iff_toNat_lt]
  · exact ite_eq_left pos
  exact ite_eq_right (Nat.not_lt.mpr pos)

theorem literal_eq {v : PAddr} (h : literal x = some v) : x.eval e = v := by
  cases x <;> simp [literal] at h
  exact h

end Value

def Regs := Reg → Value

namespace Regs

def init : Regs := Value.reg

def get (r : Regs) (d : Reg) : Value := if d = 0#5 then .lit 0 else r d
def set (r : Regs) (d : Reg) (v : Value) : Regs := fun j => if j = d then v else r j
def eval (e : Env) (r : Regs) : RegMap := fun d => (r d).eval e

theorem eval_get (e : Env) (r : Regs) (d : Reg) : (eval e r).get d = (r.get d).eval e := by
  unfold RegMap.get get
  split <;> rfl

theorem eval_set (e : Env) (r : Regs) (d : Reg) (v : Value) :
    eval e (r.set d v) = (eval e r).set d (v.eval e) := by
  funext j
  simp only [eval,set,RegMap.set]
  split <;> rfl

def write (npc : PAddr) (r : Regs) (d : Reg) (v : Option Value) : Option (PAddr × Regs) :=
  if d ≠ 0 then v.bind fun x => x.force fun y => some (npc,r.set d y) else none

theorem write_eq {e : Env} {pc pf : PAddr} {r s : Regs} {d : Reg} {v : Option Value} {x : PAddr}
    (h : write pc r d v = some (pf,s)) (ok : ∀ z, v = some z → x = z.eval e) :
    checkedWrite (r.eval e) [] pc d x = some (pf,⟨s.eval e,[]⟩) := by
  unfold write at h
  split at h
  · rename_i hd
    obtain ⟨z,ev,eq⟩ := Option.bind_eq_some_iff.mp h
    rw [Value.force_eq] at eq
    cases eq
    rw [checkedWrite,ite_eq_left hd,ok z ev,eval_set]
  contradiction

def integer (r : Regs) : IntegerOp → Option Value
  | .sltu s t => Value.sltu (r.get s) (r.get t)
  | .sltiu s k => Value.sltu (r.get s) (.lit (k.signExtend 64))
  | .xori s k => Value.unary (· ^^^ k.signExtend 64) (r.get s)
  | .addiw s k => Value.unary (fun x =>
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x + k.signExtend 64))) (r.get s)
  | .slliw s k => Value.unary (fun x =>
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 x <<< k.toNat)) (r.get s)
  | .srliw s k => Value.unary (fun x =>
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 x >>> k.toNat)) (r.get s)
  | .srai s k => Value.unary (fun x => LeanRV64D.Functions.shift_bits_right_arith x k) (r.get s)
  | .mul s t => Value.binary (· * ·) (r.get s) (r.get t)
  | _ => none

theorem integer_eq (e : Env) (r : Regs) (op : IntegerOp) {v : Value} (h : r.integer op = some v) :
    op.value (r.eval e) = v.eval e := by
  cases op <;> simp only [integer,reduceCtorEq] at h <;> try contradiction
  all_goals
    simp only [IntegerOp.value,eval_get]
    first | exact Value.sltu_eq e h | exact Value.binary_eq e _ h | exact Value.unary_eq e _ h

end Regs

end M0.Runtime.Reloc
