import M0.Runtime.Early.EarlyBase

/-! Reassemble owned stack slices without assigning values to untouched
bytes. All offsets in these lemmas are indices into the byte function. -/
namespace M0.Early
open MachCSL Iris Iris.BI M0.Bare

def cat (n : Nat) (xs ys : Bytes) : Bytes :=
  fun i => if i < n then xs i else ys (i - n)

def slice (xs : Bytes) (n : Nat) : Bytes := fun i => xs (n + i)

theorem cat_slice (xs : Bytes) (n : Nat) : cat n xs (slice xs n) = xs := by
  funext i
  unfold cat slice
  split
  · rfl
  rw [Nat.add_sub_of_le (by omega)]

theorem slice_slice (xs : Bytes) (m n : Nat) :
    slice (slice xs m) n = slice xs (m + n) := by
  funext i
  simp only [slice, Nat.add_assoc]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem block_cat (a : Addr) (n m : Nat) (xs ys : Bytes) :
    block (GF := GF) a (n + m) (cat n xs ys) ⊣⊢
      iprop(block a n xs ∗ block (a + BitVec.ofNat 64 n) m ys) := by
  refine (block_split _ _ _ _).trans ?_
  have he : (fun j => cat n xs ys (n + j)) = ys := by
    funext i
    rw [cat, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  rw [he]
  have hf (i : Nat) (hi : i < n) : cat n xs ys i = xs i := ite_eq_left hi
  exact ⟨sep_mono (block_congr hf) .rfl, sep_mono (block_congr (fun i hi => (hf i hi).symm)) .rfl⟩

end M0.Early
