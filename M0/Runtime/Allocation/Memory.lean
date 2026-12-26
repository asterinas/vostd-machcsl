import M0.Runtime.TailResult

/-! Byte-accurate laws for the mixed-width memory in the boot checker.
A write modifies exactly the first covering span. Its location among
the stack, device tree and data spans is immaterial to the proofs. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 1200000

def Has (m : Memory) (a : PAddr) (n : Nat) := ∃ w, Word m a n w

def put (a : PAddr) (n : Nat) (v : BitVec (8*n)) : Memory → Memory
  | [] => []
  | s :: rest => if s.covers a n then s.set a n (some v) :: rest else s :: put a n v rest

/-- The first byte and the wider access use the same span. This rules
out an earlier short span shadowing just part of a lock word. -/
def Whole (a : PAddr) (n : Nat) (m : Memory) :=
  ∀ s ∈ m, s.covers a 1 = true → s.covers a n = true

variable {a b : PAddr} {n k : Nat} {m : Memory} {x : BitVec (8*n)} {y : BitVec (8*k)}

theorem cons_word {s : Span} (h : s.covers a n ≠ true) :
    Word (s :: m) a n x ↔ Word m a n x := by
  unfold Word
  rw [access, ite_eq_right h]
  cases access a n none m with
  | none => simp
  | some q => cases q; simp

theorem head_word {s : Span} (h : s.covers a n = true) :
    Word (s :: m) a n x ↔ s.read a n = x := by
  simp [Word, access, h, Span.set]

theorem write_ok (h : Word m a n x) (v : BitVec (8*n)) :
    access a n (some v) m = some (x, put a n v m) := by
  induction m with
  | nil => contradiction
  | cons s rest ih =>
    rw [put, access]
    split
    · rename_i hc
      rw [(head_word hc).mp h]
    · rename_i hc
      rw [ih ((cons_word hc).mp h)]
      rfl

theorem read_ext (f g : Bytes) (off n : Nat) (h : ∀ j < n, f (off+j) = g (off+j)) :
    read f off n = read g off n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Early.read, Early.read, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem read_word (f : Bytes) (off n : Nat) (v : BitVec (8*n))
    (h : ∀ j < n, f (off+j) = nthByte v j) : read f off n = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have ht : j/8 < n := by omega
  have eq := congrArg (fun x : BitVec 8 => x.getLsbD (j%8))
    ((nth_read f off n (j/8) ht).trans (h _ ht))
  have len : j % 8 < 8 := by omega
  simp only [nthByte, BitVec.getLsbD_extractLsb', len, decide_true, Bool.true_and,
    show 8*(j/8)+j%8 = j by omega] at eq
  exact eq

theorem same (h : Has m a n) (v : BitVec (8*n)) : Word (put a n v m) a n v := by
  obtain ⟨w,hw⟩ := h
  induction m with
  | nil => contradiction
  | cons s rest ih =>
    rw [put]
    split
    · rename_i hc
      apply (head_word (s := s.set a n (some v)) hc).mpr
      apply read_word
      intro j hj
      simp only [Span.set, Span.offset, write, Nat.add_sub_cancel_left]
      rw [ite_eq_left (by omega)]
    · rename_i hc
      exact (cons_word hc).mpr (ih ((cons_word hc).mp hw))

theorem other (h : Word m b k y) (sep : apart a n b k) (v : BitVec (8*n)) :
    Word (put a n v m) b k y := by
  induction m with
  | nil => contradiction
  | cons s rest ih =>
    rw [put]
    by_cases hb : s.covers b k = true
    · have eq := (head_word hb).mp h
      split
      · rename_i ha
        apply (head_word (s := s.set a n (some v)) hb).mpr
        refine Eq.trans ?_ eq
        apply read_ext
        intro j hj
        simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at ha hb
        unfold apart at sep
        simp only [Span.set, Span.offset, write]
        rw [ite_eq_right (by omega)]
      · exact (head_word hb).mpr eq
    · have eq := (cons_word hb).mp h
      split
      · exact (cons_word (s := s.set a n (some v)) hb).mpr eq
      · exact (cons_word hb).mpr (ih eq)

theorem Has.put (h : Has m b k) (a : PAddr) (n : Nat) (v : BitVec (8*n)) :
    Has (Allocation.put a n v m) b k := by
  induction m with
  | nil => obtain ⟨_,h⟩ := h; contradiction
  | cons s rest ih =>
    rw [Allocation.put]
    by_cases hb : s.covers b k = true
    · split
      · exact ⟨_, (head_word (s := s.set a n (some v)) hb).mpr rfl⟩
      · exact ⟨_, (head_word hb).mpr rfl⟩
    · obtain ⟨w,hw⟩ := h
      have eq := (cons_word hb).mp hw
      split
      · exact ⟨_, (cons_word (s := s.set a n (some v)) hb).mpr eq⟩
      · obtain ⟨w',hw'⟩ := ih ⟨w,eq⟩
        exact ⟨_, (cons_word hb).mpr hw'⟩

theorem Whole.put (h : Whole b k m) (a : PAddr) (n : Nat) (v : BitVec (8*n)) :
    Whole b k (Allocation.put a n v m) := by
  induction m with
  | nil => exact h
  | cons s rest ih =>
    simp only [Whole, List.forall_mem_cons] at h
    rw [Allocation.put]
    split
    · exact (List.forall_mem_cons).mpr ⟨h.1, h.2⟩
    · exact (List.forall_mem_cons).mpr ⟨h.1, ih h.2⟩

end M0.Runtime.Allocation
