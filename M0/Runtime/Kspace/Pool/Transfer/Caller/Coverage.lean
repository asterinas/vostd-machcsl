import M0.Runtime.Kspace.Pool.Transfer.Caller.Spec

/-! The loop partitions a large global block into order-17 blocks.
Each byte has a unique destination index. In particular, a wrapped
cursor after the final call cannot become an insertion address. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Caller.Series
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Buddy (chunkBytes)

variable {α : Type} {w : Model α} {x y : α} {a : PAddr} {k n : Nat}

theorem splitSize (big : 17 ≤ k) : chunkBytes k = 2^(k-17) * chunkBytes 17 := by
  rw [chunkBytes,chunkBytes,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel big]

theorem limit (small : k < 32) (aligned : a.toNat % chunkBytes k = 0) :
    a.toNat + chunkBytes k ≤ 2^64 := by
  have div : chunkBytes k ∣ 2^64 := by
    rw [show chunkBytes k = 2^(k+12) by rw [Nat.pow_add]; rfl]
    exact Nat.pow_dvd_pow _ (by omega)
  have room := Nat.le_of_dvd (Nat.sub_pos_of_lt a.isLt)
    (Nat.dvd_sub div (Nat.dvd_of_mod_eq_zero aligned))
  omega

theorem atIndex (h : Series w x a n y) (upper : a.toNat + n * chunkBytes 17 ≤ 2^64)
    (i : Nat) (lt : i < n) :
    ∃ u v b, w.insert u b 17 v ∧ b.toNat = a.toNat + i * chunkBytes 17 := by
  induction h generalizing i with
  | done => omega
  | @step x y z a n one rest ih =>
    cases i with
    | zero => exact ⟨x,y,a,one,by simp⟩
    | succ i =>
      rw [Nat.succ_mul] at upper
      have pos : 0 < n * chunkBytes 17 := Nat.mul_pos (by omega) (by decide +kernel)
      have nextAddr : (a + Buddy.size 17).toNat = a.toNat + chunkBytes 17 := by
        rw [BitVec.toNat_add,Buddy.size_nat (by decide),Nat.mod_eq_of_lt (by omega)]
      obtain ⟨u,v,b,send,addr⟩ := ih (by rw [nextAddr]; omega) i (by omega)
      exact ⟨u,v,b,send,by rw [addr,nextAddr,Nat.succ_mul]; omega⟩

def covers (a : PAddr) (i byte : Nat) : Prop :=
  a.toNat + i * chunkBytes 17 ≤ byte ∧ byte < a.toNat + (i+1) * chunkBytes 17

theorem partition (h : Series w x a (2^(k-17)) y) (small : k < 32) (big : 18 ≤ k)
    (aligned : a.toNat % chunkBytes k = 0) (byte : Nat) (lo : a.toNat ≤ byte)
    (hi : byte < a.toNat + chunkBytes k) :
    ∃ i u v b, i < 2^(k-17) ∧ w.insert u b 17 v ∧
      b.toNat = a.toNat + i * chunkBytes 17 ∧ b.toNat % chunkBytes 17 = 0 ∧
      b.toNat ≤ byte ∧ byte < b.toNat + chunkBytes 17 ∧
      b.toNat + chunkBytes 17 ≤ a.toNat + chunkBytes k ∧
      (∀ j, covers a j byte ↔ j = i) := by
  have upper := limit small aligned
  have eq := splitSize (k := k) (by omega)
  rw [eq] at hi upper aligned ⊢
  let i := (byte-a.toNat) / chunkBytes 17
  have pos : 0 < chunkBytes 17 := by decide +kernel
  have lt : i < 2^(k-17) := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  obtain ⟨u,v,b,send,addr⟩ := h.atIndex upper i lt
  have start : i * chunkBytes 17 ≤ byte-a.toNat :=
    (Nat.le_div_iff_mul_le pos).mp (Nat.le_refl _)
  have stop : byte-a.toNat < (i+1) * chunkBytes 17 :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have last := Nat.mul_le_mul_right (chunkBytes 17) lt
  rw [Nat.succ_mul] at stop last
  refine ⟨i,u,v,b,lt,send,addr,?_,by omega,by omega,by omega,?_⟩
  · rw [addr]
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_add (Nat.dvd_trans (Nat.dvd_mul_left _ _)
      (Nat.dvd_of_mod_eq_zero aligned)) (Nat.dvd_mul_left _ _)
  intro j
  constructor
  · intro hj
    have lower : j ≤ i := (Nat.le_div_iff_mul_le pos).mpr (by have := hj.1; omega)
    have higher : i < j + 1 := (Nat.div_lt_iff_lt_mul pos).mpr (by have := hj.2; omega)
    omega
  intro e
  subst j
  unfold covers
  rw [Nat.succ_mul]
  omega

end M0.Runtime.Kspace.Pool.Transfer.Caller.Series
