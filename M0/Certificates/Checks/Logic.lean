import M0.Certificates.Checks.Arithmetic

/-! Alignment and branch rules for address and length parameters. -/
namespace M0.Runtime.Reloc.Pattern
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 3800000
set_option maxRecDepth 32768

namespace Arg

def mask (x y : Word) : Option Word :=
  if y = Word.val (-1) then some x
  else if x = Word.val (-1) then some y
  else if x = Word.val 0 ∨ y = Word.val 0 then some (Word.val 0)
  else do return Word.val ((← x.known) &&& (← y.known))

def band : Arg → Arg → Option Arg
  | .lit x,.lit y => (mask x y).map lit
  | .lit x,.ptr y => if x = Word.val (-1) then some (.ptr y) else none
  | .ptr x,.lit y => if y = Word.val (-8) ∧ (x.axis = .fixed ∨ x.axis = .body ∨ x.axis = .names ∨ x.axis = .structOffset ∨ x.axis.alignedField = true)
      then some (.ptr ⟨x.axis,x.low &&& (-8)⟩) else none
  | _,_ => none

variable (p : Params) {a b z : Arg} {x y : Word}

theorem ones (v : PAddr) : v &&& (-1) = v ∧ (-1) &&& v = v := by
  rw [show (-1 : PAddr) = BitVec.allOnes 64 by decide]
  exact ⟨BitVec.and_allOnes,BitVec.allOnes_and⟩

theorem mask_ok {w : Word} (h : mask x y = some w) :
    x.eval p &&& y.eval p = w.eval p := by
  unfold mask at h
  split at h
  · rename_i e
    cases h
    rw [e,Word.const_eval,(ones _).1]
  split at h
  · rename_i e
    cases h
    rw [e,Word.const_eval,(ones _).2]
  split at h
  · rename_i zero
    cases h
    rcases zero with hx|hy
    · simp [hx]
    · simp [hy]
  obtain ⟨_,l,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,r,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  rw [Word.known_ok p l,Word.known_ok p r,Word.const_eval]

theorem band_ok (h : band a b = some z) :
    (a.eval p).band (b.eval p) = some (z.eval p) := by
  cases a <;> cases b <;> simp only [band,Option.map_eq_some_iff,reduceCtorEq] at h <;> try contradiction
  · obtain ⟨_,e,rfl⟩ := h
    simp only [eval,Value.band,mask_ok p e]
  · split at h <;> try contradiction
    rename_i e
    cases h
    simp only [eval,e,Word.const_eval,Value.band,show (-1 : PAddr) = BitVec.allOnes 64 by decide,ite_true]
  · split at h <;> try contradiction
    rename_i e
    cases h
    rcases e.2 with fixed | reloc
    · simp [eval,e.1,Value.band,Word.eval,fixed,p.zero,Word.val]
    simp only [eval,e.1,Word.const_eval,Value.band,ite_true,Word.align p _ reloc]

def test (op : bop) : Arg → Arg → Option Bool
  | .lit x,.lit y => x.predicate op y
  | .ptr x,.ptr y => match op with
    | .BEQ | .BNE => x.predicate op y
    | _ => none
  | .ptr x,.lit y =>
    if x.top < 2^32 ∧ y = Word.val 0 then
      match op with
      | .BEQ => some false
      | .BNE => some true
      | _ => none
    else none
  | _,_ => none

theorem test_ok {op : bop} {v : Bool} (h : test op a b = some v) :
    Value.test op (a.eval p) (b.eval p) = some v := by
  cases a <;> cases b <;> simp only [test,reduceCtorEq] at h <;> try contradiction
  · simp only [eval,Value.test,Word.pred_ok p h]
  case ptr.ptr =>
    cases op <;> simp only [reduceCtorEq] at h <;> try contradiction
    all_goals simp only [eval,Value.test,Word.pred_ok p h]
  rename_i x y
  split at h <;> try contradiction
  rename_i e
  have small : (x.eval p).toNat < 2^32 := by
    have lim := e.1
    rw [Word.nat p _ (decide_eq_true (by omega))]
    unfold Word.top at lim
    have := p.bound x.axis
    omega
  simp only [eval,Value.test,e.2,Word.const_eval,small,ite_true,true_and]
  exact h

def sltu : Arg → Arg → Option Arg
  | .lit x,.lit y => (x.predicate .BLTU y).map fun t => lit (Word.val (if t then 1 else 0))
  | .lit x,.ptr k =>
    if x = Word.val 0 ∧ k.top < 2^32 then some (.lit (Word.val 1)) else none
  | .ptr k,.lit y =>
    if y = Word.val 1 ∧ k.top < 2^32 then some (.lit (Word.val 0)) else none
  | _,_ => none

theorem sltu_ok (h : sltu a b = some z) :
    Value.sltu (a.eval p) (b.eval p) = some (z.eval p) := by
  cases a <;> cases b <;> simp only [sltu,Option.map_eq_some_iff,reduceCtorEq] at h
  · obtain ⟨_,e,rfl⟩ := h
    have k := Word.pred_ok p e
    rw [bcond] at k
    simp only [eval,Value.sltu,k,Word.const_eval]
  all_goals
    split at h <;> try contradiction
    rename_i e
    cases h
    have small := (show ∀ k : Word, k.top < 2^32 → (k.eval p).toNat < 2^32 from by
      intro k lim
      rw [Word.nat p _ (decide_eq_true (by omega))]
      unfold Word.top at lim
      have := p.bound k.axis
      omega) _ e.2
    simp only [eval,e.1,Word.const_eval,Value.sltu,small,true_and,ite_true]

def unary (f : PAddr → PAddr) : Arg → Option Arg
  | .lit x => x.known.map (fun v => .lit (Word.val (f v)))
  | _ => none

theorem unary_ok (f : PAddr → PAddr) (h : unary f a = some z) :
    Value.unary f (a.eval p) = some (z.eval p) := by
  cases a <;> simp only [unary,Option.map_eq_some_iff,reduceCtorEq] at h
  obtain ⟨_,e,rfl⟩ := h
  simp only [eval,Value.unary,Word.known_ok p e,Word.const_eval]

def binary (f : PAddr → PAddr → PAddr) : Arg → Arg → Option Arg
  | .lit x,.lit y => do return lit (Word.val (f (← x.known) (← y.known)))
  | _,_ => none

theorem binary_ok (f : PAddr → PAddr → PAddr) (h : binary f a b = some z) :
    Value.binary f (a.eval p) (b.eval p) = some (z.eval p) := by
  cases a <;> cases b <;> simp only [binary,reduceCtorEq] at h
  obtain ⟨_,l,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,r,eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  simp only [eval,Value.binary,Word.known_ok p l,Word.known_ok p r,Word.const_eval]

end Arg
end M0.Runtime.Reloc.Pattern
