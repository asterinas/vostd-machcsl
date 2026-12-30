import M0.Certificates.Checks.Word

/-! Operations in the iterator that move a cursor, change a remaining
length or test the end of a string. Unsupported combinations fail. -/

namespace M0.Runtime.Reloc.Pattern
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Word

def sameBoundary : Axis → Axis → Bool
  | .afterField f, .roomAfter g => f == g
  | .roomAfter f, .afterField g => f == g
  | _, _ => false

private theorem boundary (p : Params) {a b : Axis} (h : sameBoundary a b = true) :
    p.delta .names = p.delta a + p.delta b := by
  unfold sameBoundary at h
  split at h
  · obtain rfl := beq_iff_eq.mp h
    exact p.fieldEnd _
  · obtain rfl := beq_iff_eq.mp h
    rw [Nat.add_comm]
    exact p.fieldEnd _
  contradiction

def plus (x y : Word) : Option Word :=
  if y.axis = .fixed then some (x.shift y.low)
  else if x.axis = .fixed then some (y.shift x.low)
  else if (x.axis = .stringBytes ∧ y.axis = .names) ∨
      (x.axis = .names ∧ y.axis = .stringBytes) then some ⟨.stringsEnd,x.low+y.low⟩
  else if (x.axis = .structOffset ∧ y.axis = .extent) ∨
      (x.axis = .extent ∧ y.axis = .structOffset) then some ⟨.names,x.low+y.low⟩
  else if sameBoundary x.axis y.axis then some ⟨.names,x.low+y.low⟩
  else none

def minus (x y : Word) : Option Word :=
  if y.axis = .fixed then some (x.shift (-y.low))
  else if x.axis = y.axis then some (val (x.low-y.low))
  else if x.axis = .fixed ∧ (y.axis = .remaining ∨ y.axis = .names ∨ y.axis = .stringBytes ∨ y.axis = .extent ∨ y.axis.isRoom = true) then some (y.neg.shift x.low)
  else none

def known (x : Word) := if x.axis = .fixed then some x.low else none

variable (p : Params) {x y z : Word}
theorem known_ok {v : PAddr} (h : x.known = some v) : x.eval p = v := by
  unfold known at h
  split at h <;> try contradiction
  rename_i e
  cases h
  simp [eval,e,p.zero]

theorem plus_ok (h : plus x y = some z) : x.eval p + y.eval p = z.eval p := by
  unfold plus at h
  split at h
  · rename_i e
    cases h
    simp [eval,e,p.zero,shift,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 (p.delta x.axis))]
  split at h
  · rename_i e
    cases h
    rw [shift_eval,BitVec.add_comm]
    simp [eval,e,p.zero]
  split at h
  · rename_i e
    cases h
    rcases e with ⟨a,b⟩|⟨a,b⟩ <;>
      simp only [eval,a,b,p.strings,BitVec.ofNat_add] <;> ac_rfl
  split at h
  · rename_i e
    cases h
    rcases e with ⟨a,b⟩|⟨a,b⟩ <;>
      simp only [eval,a,b,p.structureEnd,BitVec.ofNat_add] <;> ac_rfl
  split at h <;> try contradiction
  rename_i e
  cases h
  simp only [eval,boundary p e,BitVec.ofNat_add]
  ac_rfl

theorem minus_ok (h : minus x y = some z) : x.eval p - y.eval p = z.eval p := by
  unfold minus at h
  split at h
  · rename_i e
    cases h
    rw [shift_eval,BitVec.sub_eq_add_neg]
    simp [eval,e,p.zero]
  split at h
  · rename_i e
    cases h
    rw [const_eval,eval,eval,e,BitVec.sub_eq_add_neg,BitVec.neg_add,
      BitVec.add_assoc,BitVec.add_comm _ (-y.low - _),BitVec.sub_add_cancel,
      BitVec.sub_eq_add_neg]
  split at h
  · rename_i e
    cases h
    rw [shift_eval,neg_eval p _ e.2,BitVec.add_comm,BitVec.sub_eq_add_neg]
    simp [eval,e.1,p.zero]
  contradiction

/-- A NOP before the selected subtree makes node_find compare the
minimum record size with the remaining structure length using blt. -/
private def signedLt (x y : Word) : Option Bool :=
  if x.top < 2^63 ∧ y.top < 2^63 then
    if y = val 0 then some false else (cmp x y).map (· == .lt)
  else none

private theorem nonnegative (h : x.top < 2^63) :
    (x.eval p).toInt = ((x.eval p).toNat : Int) := by
  have le : (x.eval p).toNat < 2^63 := by
    rw [nat p _ (decide_eq_true (by omega))]
    have := p.bound x.axis
    unfold top at h
    omega
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem signedLt_ok {b : Bool} (h : signedLt x y = some b) :
    (x.eval p).slt (y.eval p) = b := by
  unfold signedLt at h
  split at h <;> try contradiction
  rename_i bound
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt,nonnegative p bound.1,nonnegative p bound.2]
  split at h
  · rename_i e
    cases h
    simp [e]
  obtain ⟨o,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [← cmp_ok p _ _ ok]
  simp only [Int.ofNat_lt,beq_iff_eq,Nat.compare_eq_lt]

def predicate (op : bop) (x y : Word) : Option Bool :=
  if x.axis = .fixed ∧ y.axis = .fixed then some (bcond op x.low y.low)
  else match op with
  | .BEQ => (cmp x y).map (· == .eq)
  | .BNE => (cmp x y).map (· != .eq)
  | .BLTU => if coversEnd x y then some false else (cmp x y).map (· == .lt)
  | .BGEU => if coversEnd x y then some true else (cmp x y).map (· != .lt)
  | .BLT => signedLt x y
  | .BGE => (signedLt x y).map Bool.not

theorem pred_ok {op : bop} {b : Bool} (h : predicate op x y = some b) :
    bcond op (x.eval p) (y.eval p) = b := by
  by_cases a : x.axis = .fixed ∧ y.axis = .fixed
  · unfold predicate at h
    rw [ite_eq_left a] at h
    cases h
    simp [eval,a.1,a.2,p.zero]
  cases op <;> simp only [predicate,ite_eq_right a,Option.map_eq_some_iff] at h <;> try contradiction
  case' BLTU | BGEU =>
    split at h
    · rename_i bound
      cases h
      have le := end_le p _ _ bound
      simp [bcond]
      exact Bool.eq_false_iff.mpr (fun lt => Nat.not_lt.mpr le (BitVec.ult_iff_toNat_lt.mp lt))
    rw [Option.map_eq_some_iff] at h
  case BLT => exact signedLt_ok p h
  case BGE =>
    obtain ⟨_,ok,rfl⟩ := h
    rw [bcond,signedLt_ok p ok]
  all_goals
    obtain ⟨o,ok,rfl⟩ := h
    rw [← cmp_ok p _ _ ok]
    apply Bool.eq_iff_iff.mpr
    simp only [bcond,beq_iff_eq,bne_iff_ne,ne_eq,Bool.not_eq_true',Bool.eq_false_iff,
      BitVec.ult_iff_toNat_lt,← BitVec.toNat_inj,Nat.compare_eq_lt,Nat.compare_eq_eq]

end Word

inductive Arg where
  | lit (x : Word)
  | ptr (x : Word)
  | reg (id : Reg)
  deriving DecidableEq

namespace Arg
def eval (p : Params) : Arg → Value
  | .lit x => .lit (x.eval p)
  | .ptr x => .ptr (x.eval p)
  | .reg id => .reg id

def const : Value → Arg
  | .lit x => .lit (Word.val x)
  | .ptr x => .ptr (Word.val x)
  | .reg id => .reg id

def fixed : Arg → Option Value
  | .lit x => x.known.map Value.lit
  | .ptr x => x.known.map Value.ptr
  | .reg id => some (.reg id)

variable (p : Params) {a b z : Arg}

@[simp] theorem const_eval (v : Value) : (const v).eval p = v := by
  cases v <;> simp [const,eval]

theorem fixed_ok {v : Value} (h : a.fixed = some v) : a.eval p = v := by
  cases a with
  | reg => cases h; rfl
  | _ =>
    obtain ⟨_,e,rfl⟩ := Option.map_eq_some_iff.mp h
    simp [eval,Word.known_ok p e]

def add : Arg → Arg → Option Arg
  | .lit x,.lit y => (x.plus y).map lit
  | .ptr x,.lit y | .lit x,.ptr y => (x.plus y).map ptr
  | .reg d,.lit x | .lit x,.reg d => if x = Word.val 0 then some (.reg d) else none
  | _,_ => none

def sub : Arg → Arg → Option Arg
  | .lit x,.lit y | .ptr x,.ptr y => (x.minus y).map lit
  | .ptr x,.lit y => (x.minus y).map ptr
  | _,_ => none

theorem add_ok (h : add a b = some z) :
    (a.eval p).add (b.eval p) = some (z.eval p) := by
  cases a <;> cases b <;> simp only [add,Option.map_eq_some_iff,reduceCtorEq] at h <;> try contradiction
  all_goals first
    | obtain ⟨_,e,rfl⟩ := h; simp only [eval,Value.add,Word.plus_ok p e]
    | split at h <;> try contradiction
      rename_i e
      cases h
      simp [eval,Value.add,e]

theorem sub_ok (h : sub a b = some z) :
    (a.eval p).sub (b.eval p) = some (z.eval p) := by
  cases a <;> cases b <;> simp only [sub,Option.map_eq_some_iff,reduceCtorEq] at h <;> try contradiction
  all_goals obtain ⟨_,e,rfl⟩ := h; simp only [eval,Value.sub,Word.minus_ok p e]

end Arg
end M0.Runtime.Reloc.Pattern
