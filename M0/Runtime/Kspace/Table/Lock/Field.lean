import M0.Runtime.Allocation.Narrow
import M0.Runtime.Metadata.Borrow.Segment.Subword

/-! The first word of a descriptor contains the child count. The
next includes the lock byte and padding. Ownership makes agreement
of the overlapping reads a theorem, even with arbitrary padding. -/
namespace M0.Runtime.Kspace.Table.Lock
open MachCSL M0.Early Allocation Metadata.Borrow
open Report (Word)
open Iris Iris.BI Iris.ProofMode

variable {m : Memory} {a : PAddr} {x : BitVec 32}

theorem lowMask (byte : nthByte (n := 4) x 0 = 0) : x &&& 255 = 0 := by
  have low := congrArg BitVec.toNat byte
  change (x.toNat >>> 0) % 2 ^ 8 = 0 at low
  rw [Nat.shiftRight_zero] at low
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 8).trans low

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem half (word : Word m a 4 x) :
    owns (GF := GF) m ⊢ ⌜Word m a 2 (x.extractLsb' 0 16)⌝ := by
  iintro Hm
  ihave %whole := Segment.whole word (by decide) $$ Hm
  ipureintro
  exact whole.low word (k := 2) (by decide) (by decide)

theorem unlocked (narrow : Word m a 2 0) (wide : Has m a 4) :
    owns (GF := GF) m ⊢ ⌜∃ y : BitVec 32, Word m a 4 y ∧ y &&& 255 = 0⌝ := by
  obtain ⟨y,word⟩ := wide
  iintro Hm
  ihave %read := half word $$ Hm
  ipureintro
  have eq : y.extractLsb' 0 16 = 0 := congrArg Prod.fst (Option.some.inj (read.symm.trans narrow))
  refine ⟨y,word,lowMask ?_⟩
  have first := congrArg (fun z => BitVec.extractLsb' 0 8 z) eq
  simp only [BitVec.extractLsb'_extractLsb'_of_le (by decide : 0 + 8 ≤ 16)] at first
  exact first

end M0.Runtime.Kspace.Table.Lock
