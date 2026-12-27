import M0.Runtime.Early.EarlySchedule

/-! Observe a finite part of the execution result, and keep everything
else existential in the Iris postcondition. Evaluation remains symbolic
on registers and data bytes that the path does not inspect. -/

namespace M0.Early

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 1200000

def checkWord (x y : Addr) : Bool := withWord x (fun v => v == y)

theorem checkWord_eq (x y : Addr) : checkWord x y = true ↔ x = y := by
  rw [checkWord, withWord_eq, beq_iff_eq]

def observe {α : Type} (pc : Addr) (s : State) (xs : List Site) (pf : Addr)
    (check : State → Option α) : Option α :=
  match run pc s xs with
  | some (a, u) => if checkWord a pf then check u else none
  | none => none

section Execution

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem observe_path {α : Type} (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (pc : Addr) (s : State) (xs : List Site) (pf : Addr)
    (check : State → Option α) (out : α) (Q : IProp GF)
    (h : observe pc s xs pf check = some out)
    (hpost : ∀ t, check t = some out → t.own cpu ⊢ Q) :
    path cpu c pc (s.own cpu) (code xs) pf Q := by
  unfold observe at h
  cases he : run pc s xs with
  | none => rw [he] at h; contradiction
  | some p =>
    obtain ⟨p, t⟩ := p
    simp only [he, checkWord_eq] at h
    split at h
    case isFalse => contradiction
    rename_i hp
    subst pf
    exact (run_path cpu c hc pc s xs p t he).consequence .rfl (hpost t h)

end Execution

/-- A finite sample of an input byte range, packed little-endian.
Only positions set in the bit mask are fixed. All others, including
the firmware entropy bytes, remain parameters of the theorem. -/
structure Sample where
  off : Nat
  len : Nat
  mask : Nat
  data : Nat

def Sample.byte (t : Sample) (i : Nat) : BitVec 8 := BitVec.ofNat 8 (t.data >>> (8 * i))

def Sample.overlay (t : Sample) (xs : Bytes) (j : Nat) : BitVec 8 :=
  if t.off ≤ j ∧ j < t.off + t.len ∧ t.mask.testBit (j - t.off) then t.byte (j - t.off)
  else xs j

def Sample.matchesBytes (t : Sample) (xs : Bytes) : Bool :=
  (List.range t.len).all fun i => !t.mask.testBit i || xs (t.off + i) == t.byte i

theorem Sample.overlay_eq (t : Sample) (xs : Bytes) (h : t.matchesBytes xs = true) :
    t.overlay xs = xs := by
  funext j
  unfold overlay
  split
  · rename_i hj
    have he := List.all_eq_true.mp h (j - t.off) (List.mem_range.mpr (by omega))
    simp only [hj.2.2, Bool.not_true, Bool.false_or, beq_iff_eq,
      Nat.add_sub_of_le hj.1] at he
    exact he.symm
  rfl

end M0.Early
