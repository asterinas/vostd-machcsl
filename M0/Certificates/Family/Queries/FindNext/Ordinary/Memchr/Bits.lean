import M0.Certificates.Family.Queries.FindNext.Ordinary.Locate

/-! A vector iteration can advance only when neither word contains '@'.
A matching byte is zero after the xor. At that position the subtraction
can borrow at most one from the next higher byte. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Validate (Text writeReg branch)
open ByteScan (Storage Loop Result search preserve)

set_option maxHeartbeats 5400000
set_option maxRecDepth 65536

def bias : PAddr := 0x0101010101010100
def repeated : PAddr := 0x4040404040404040

def mark (x : PAddr) :=
  let u := x ^^^ repeated
  (bias-u) ||| u

def checked (x y : PAddr) := (mark x &&& mark y) &&& Ascii.mask

private theorem digit {x : PAddr} {k : Nat} (ok : k < 8)
    (zero : nthByte (n:=8) x k = 0#8) :
    (bias-x).getLsbD (8*k+7) = false := by
  have neg (i : Nat) (lt : i < 8) : (~~~x).getLsbD (8*k + i) = true := by
    have z := congrArg (fun y => y.getLsbD i) zero
    simp only [nthByte,BitVec.getLsbD_extractLsb',decide_eq_true lt,
      Bool.true_and,BitVec.getLsbD_zero] at z
    simp only [BitVec.getLsbD_not,z,decide_eq_true (show 8*k + i < 64 by omega)]
    rfl
  have low : (bias+1#64).getLsbD (8*k) = true :=
    (show ∀ i : Fin 8, (bias+1#64).getLsbD (8 * i.val) = true from by decide +kernel) ⟨k,ok⟩
  have high : (bias+1#64).getLsbD (8*k+7) = false :=
    (show ∀ i : Fin 8, (bias+1#64).getLsbD (8 * i.val+7) = false from by decide +kernel) ⟨k,ok⟩
  have carry (i : Nat) (lt : i < 7) :
      BitVec.carry (8*k + i+1) (bias+1#64) (~~~x) false = true := by
    induction i with
    | zero =>
      have ng := neg 0 (by decide)
      rw [Nat.add_zero] at ng ⊢
      rw [BitVec.carry_succ,ng,low]
      rfl
    | succ i ih =>
      rw [BitVec.carry_succ,neg (i+1) (by omega),Nat.add_succ,ih (by omega)]
      cases (bias+1#64).getLsbD (8*k + i+1) <;> rfl
  rw [BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add,BitVec.add_comm (~~~x),←BitVec.add_assoc,
    BitVec.getLsbD_add (by omega),neg 7 (by decide),high]
  have c := carry 6 (by decide)
  change BitVec.carry (8*k+7) (bias+1#64) (~~~x) false = true at c
  rw [c]
  rfl

private theorem absent {x : PAddr} {k : Nat} (ok : k < 8)
    (clean : mark x &&& Ascii.mask = Ascii.mask) :
    nthByte (n:=8) x k ≠ 64 := by
  intro hit
  have c : nthByte (n:=8) repeated k = 64 :=
    (show ∀ i : Fin 8, nthByte (n:=8) repeated i.val = 64 from by decide +kernel) ⟨k,ok⟩
  have m : nthByte (n:=8) Ascii.mask k = 128 :=
    (show ∀ i : Fin 8, nthByte (n:=8) Ascii.mask i.val = 128 from by decide +kernel) ⟨k,ok⟩
  have z : nthByte (n:=8) (x ^^^ repeated) k = 0#8 := by
    unfold nthByte at *
    rw [BitVec.extractLsb'_xor,c,hit]
    rfl
  have clear := digit ok z
  have test := congrArg (fun t => (nthByte (n:=8) t k).getLsbD 7) clean
  unfold nthByte at m z
  simp only [mark,nthByte,BitVec.extractLsb'_and,BitVec.extractLsb'_or,m,z,BitVec.or_zero,
    BitVec.getLsbD_and,BitVec.getLsbD_extractLsb',clear] at test
  change false = true at test
  contradiction

private theorem left {x y z : PAddr} (h : (x &&& y) &&& z = z) : x &&& z = z := by
  calc
    x &&& z = x &&& ((x &&& y) &&& z) := by rw [h]
    _ = (x &&& y) &&& z := by rw [←BitVec.and_assoc,←BitVec.and_assoc,BitVec.and_self]
    _ = z := h

theorem skipped {data : Bytes} {i : Nat}
    (ok : checked (Early.read data i 8) (Early.read data (i+8) 8) = Ascii.mask) :
    ∀ k < 16, data (i+k) ≠ 64 := by
  unfold checked at ok
  intro k hk
  by_cases small : k < 8
  · have one := absent small (left ok)
    rwa [nth_read _ _ _ _ small] at one
  rw [BitVec.and_comm (mark (Early.read data i 8))] at ok
  have end_ : k-8 < 8 := by omega
  have two := absent end_ (left ok)
  rwa [nth_read _ _ _ _ end_,show i+8+(k-8) = i+k by omega] at two

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
