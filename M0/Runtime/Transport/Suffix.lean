import M0.Runtime.Transport.Memory
import M0.Runtime.Allocation.Memory
import M0.Runtime.TailMemoryBase

/-! A suffix can be kept separate throughout a replay. The coverage
condition is needed only to read the saved word back at the end. -/

namespace M0.Runtime.Simulation
open MachCSL LeanRV64D M0.Early

set_option maxHeartbeats 1500000

def clear (a : PAddr) (n : Nat) (m : Memory) := ∀ s ∈ m, s.covers a n ≠ true

theorem clear_cons {a : PAddr} {n : Nat} {s : Span} {m : Memory} :
    clear a n (s :: m) ↔ s.covers a n ≠ true ∧ clear a n m := by
  simp [clear]

theorem extend {a b : PAddr} {n k : Nat} {m m' : Memory}
    {v : Option (BitVec (8*n))} {w : BitVec (8*n)} (rest : Memory)
    (hc : clear b k m) (h : Early.access a n v m = some (w,m')) :
    Early.access a n v (m ++ rest) = some (w,m' ++ rest) ∧ clear b k m' := by
  induction m generalizing m' with
  | nil => contradiction
  | cons s m ih =>
    obtain ⟨hs,hm⟩ := clear_cons.mp hc
    rw [Early.access] at h
    rw [List.cons_append, Early.access]
    split at h
    · rename_i yes
      cases h
      rw [ite_eq_left yes]
      refine ⟨rfl,clear_cons.mpr ⟨?_,hm⟩⟩
      cases v <;> exact hs
    rename_i no
    obtain ⟨⟨_,tail⟩,hx,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    obtain ⟨out,hc'⟩ := ih hm hx
    rw [ite_eq_right no, out]
    exact ⟨rfl,clear_cons.mpr ⟨hs,hc'⟩⟩

def suffix (a : PAddr) (n : Nat) (rest : Memory) : Simulation where
  rel m t := clear a n m ∧ t = m ++ rest
  access := by
    rintro m m' t b k v w ⟨hc,rfl⟩ h
    obtain ⟨lift,hc'⟩ := extend rest hc h
    exact ⟨_,lift,hc',rfl⟩

theorem suffix_word {a : PAddr} {n : Nat} {m rest : Memory} {v : BitVec (8*n)}
    (hc : clear a n m) (h : Report.Word rest a n v) : Report.Word (m ++ rest) a n v := by
  induction m with
  | nil => exact h
  | cons s m ih =>
    obtain ⟨hs,hm⟩ := clear_cons.mp hc
    exact (Allocation.cons_word hs).mpr (ih hm)

theorem single_word (a : PAddr) (n : Nat) (x : BitVec (8*n)) :
    Report.Word [⟨a,n,nthByte x⟩] a n x := by
  let s : Span := ⟨a,n,nthByte x⟩
  have h : s.read a n = x := by
    unfold Span.read
    refine Allocation.read_word _ _ n x ?_
    intro j _
    change nthByte x ((a.toNat - a.toNat) + j) = _
    rw [Nat.sub_self, Nat.zero_add]
  have hit : s.covers a n = true := by simp [Span.covers,s]
  change Early.access a n none [s] = some (x,[s])
  rw [Early.access, ite_eq_left hit, h]
  rfl

theorem hart_word {m : Memory} {id : Nat} (bound : id < 2^32)
    (hc : clear Rust.hartPA 4 m) :
    ∃ x : BitVec 32, Report.Word (m ++ [Input.hartSpan id]) Rust.hartPA 4 x ∧ x.toNat = id := by
  let x := BitVec.extractLsb' 0 32 (BitVec.ofNat 64 id)
  refine ⟨x,suffix_word hc ?_,?_⟩
  · exact single_word Rust.hartPA 4 x
  · have h64 : id < 2^64 := by omega
    simp [x, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt bound]

end M0.Runtime.Simulation
