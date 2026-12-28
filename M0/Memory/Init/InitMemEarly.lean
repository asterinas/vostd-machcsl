import M0.Runtime.Early.EarlyBase
import M0.Boot.PostFdt.PostFdtBase

/-! Change the granularity of exclusive physical ownership without
performing a memory access. -/

namespace M0.Early
open MachCSL Iris Iris.BI Iris.ProofMode

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem block_word (a : PAddr) (n : Nat) (vs : Bytes) (w : BitVec (8 * n))
    (h : ∀ j < n, vs j = nthByte w j) :
    block (GF := GF) a n vs ⊢ bytesPointsTo a n (DFrac.own 1) w :=
  block_congr h

theorem words_block (base : PAddr) (n : Nat) (w : Nat → PAddr) :
    Rust.PostFdt.words (GF := GF) base n w ⊢
      block base (8 * n) (fun j => nthByte (n := 8) (w (j / 8)) (j % 8)) := by
  induction n with
  | zero =>
    unfold block
    rw [Nat.mul_zero]
    exact BigSepL.bigSepL_nil_intro
  | succ n ih =>
    let vs := fun j => nthByte (n := 8) (w (j / 8)) (j % 8)
    have ht : bytesPointsTo (GF := GF) (base + BitVec.ofNat 64 (8 * n)) 8 (DFrac.own 1) (w n)
        ⊢ block (base + BitVec.ofNat 64 (8 * n)) 8 (fun j => vs (8 * n + j)) := by
      apply block_congr (xs := nthByte (n := 8) (w n))
      intro j hj
      unfold vs
      rw [show (8 * n + j) / 8 = n by omega, show (8 * n + j) % 8 = j by omega]
    rw [Rust.PostFdt.words, List.range_succ, Nat.mul_succ]
    exact BigSepL.bigSepL_snoc.1.trans <|
      (sep_mono ih ht).trans (block_split base (8 * n) 8 vs).2

theorem zero_word (a : PAddr) (n : Nat) :
    block (GF := GF) a n (fun _ => 0) ⊢ bytesPointsTo a n (DFrac.own 1) 0 := by
  apply block_word
  intro j _
  simp [nthByte]

theorem zero_words (a : PAddr) (n : Nat) :
    block (GF := GF) a (8 * n) (fun _ => 0) ⊢ Rust.PostFdt.words a n (fun _ => 0) := by
  induction n with
  | zero =>
    unfold Rust.PostFdt.words
    exact BigSepL.bigSepL_nil_intro
  | succ n ih =>
    rw [Rust.PostFdt.words, List.range_succ, Nat.mul_succ]
    exact (block_split a (8 * n) 8 (fun _ => 0)).1.trans <|
      (sep_mono ih (zero_word _ _)).trans BigSepL.bigSepL_snoc.2

end M0.Early
