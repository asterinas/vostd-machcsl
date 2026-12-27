import M0.Memory.Init.InitMemEarly
import M0.Boot.Paging.BssRows

/-! Reuse the actual stores proved by the assembly loop when the
kernel later accesses BSS globals. The unallocated intervals stay
available for subsequent proofs. -/

namespace M0.Bss
open MachCSL Iris Iris.BI Iris.ProofMode
open Rust.PostFdt

def endPA : PAddr := startPA + BitVec.ofNat 64 size

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Consecutive one-byte stores give a single contiguous zero block. -/
theorem cleared_block (base : PAddr) (n : Nat) :
    region (GF := GF) base (fun _ => 0) n ⊢ Early.block base n (fun _ => 0) := by
  induction n generalizing base with
  | zero =>
    unfold Early.block
    exact BigSepL.bigSepL_nil_intro
  | succ n ih =>
    have hbyte : bytesPointsTo (GF := GF) base 1 (DFrac.own 1) 0 ⊢
        Early.block base 1 (fun _ => 0) := by
      unfold bytesPointsTo ctxBytes Early.block
      simp [nthByte]
    rw [region, Nat.add_comm n 1]
    exact (sep_mono hbyte (ih (base + 1))).trans
      (Early.block_split base 1 n (fun _ => 0)).2

/-- The half-open interval from `lo` up to `hi`. -/
def zeroRange (lo hi : PAddr) : IProp GF :=
  Early.block lo (hi.toNat - lo.toNat) (fun _ => 0)

theorem zero_split (a b c : PAddr)
    (h : a.toNat ≤ b.toNat ∧ b.toNat ≤ c.toNat := by decide +kernel) :
    zeroRange (GF := GF) a c ⊢ zeroRange a b ∗ zeroRange b c := by
  have haddr : a + BitVec.ofNat 64 (b.toNat - a.toNat) = b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show b.toNat - a.toNat < 2^64 by omega), Nat.add_sub_of_le h.1,
      Nat.mod_eq_of_lt b.isLt]
  have hs := (Early.block_split (GF := GF) a (b.toNat - a.toNat) (c.toNat - b.toNat)
    (fun _ => 0)).1
  rw [haddr, show b.toNat - a.toNat + (c.toNat - b.toNat) = c.toNat - a.toNat by omega] at hs
  exact hs

theorem zero_range_word (a b : PAddr) (n : Nat)
    (h : b.toNat - a.toNat = n := by decide +kernel) :
    zeroRange (GF := GF) a b ⊢ bytesPointsTo a n (DFrac.own 1) 0 := by
  rw [zeroRange, h]
  exact Early.zero_word a n

theorem zero_range_words (a b : PAddr) (n : Nat)
    (h : b.toNat - a.toNat = 8 * n := by decide +kernel) :
    zeroRange (GF := GF) a b ⊢ words a n (fun _ => 0) := by
  rw [zeroRange, h]
  exact Early.zero_words a n

/-- Exactly the parts of BSS outside the published FDT record and its
two synchronization words. -/
def afterGlobals : IProp GF := iprop%
  zeroRange startPA globalPA ∗ zeroRange (oncePA + 4) earlyPA ∗ zeroRange (earlyPA + 4) endPA

theorem split_globals :
    region (GF := GF) startPA (fun _ => 0) size ⊢
      words globalPA 7 (fun _ => 0) ∗ status oncePA 0 ∗ status earlyPA 0 ∗ afterGlobals := by
  have hall : region (GF := GF) startPA (fun _ => 0) size ⊢ zeroRange startPA endPA := by
    rw [zeroRange, show endPA.toNat - startPA.toNat = size by decide +kernel]
    exact cleared_block _ _
  unfold afterGlobals status
  refine hall.trans ?_
  iintro H
  icases zero_split startPA globalPA endPA $$ H with ⟨Hbefore, H⟩
  icases zero_split globalPA oncePA endPA $$ H with ⟨Hglobal, H⟩
  icases zero_split oncePA (oncePA + 4) endPA $$ H with ⟨Honce, H⟩
  icases zero_split (oncePA + 4) earlyPA endPA $$ H with ⟨Hbetween, H⟩
  icases zero_split earlyPA (earlyPA + 4) endPA $$ H with ⟨Hearly, Hafter⟩
  ihave Hglobal := zero_range_words globalPA oncePA 7 $$ Hglobal
  ihave Honce := zero_range_word oncePA (oncePA + 4) 4 $$ Honce
  ihave Hearly := zero_range_word earlyPA (earlyPA + 4) 4 $$ Hearly
  iframe Hglobal Honce Hearly Hbefore Hbetween Hafter

end M0.Bss
