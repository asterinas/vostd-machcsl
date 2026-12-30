import M0.Runtime.Kspace.Table.DirectMap.Loop.Proof
import M0.Runtime.Kspace.Table.DirectMap.Check.Inspect
import M0.Runtime.Metadata.Borrow.Encode.Physical

/-! The complete 1 GiB chunks below the first 512 GiB boundary.
Any final partial chunk is left to the smaller-page selector. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {b : BootConfig} {s t u v : State} {a word : PAddr} {i j : Nat}

def count (b : BootConfig) := b.limit.toNat / 2^30
def offset (i : Nat) : PAddr := BitVec.ofNat 64 (i * 2^30)
def left (b : BootConfig) (i : Nat) := b.limit - offset i

theorem count_lt (small : Cursor.wide b.limit = false) : count b < 512 := by
  simp only [Cursor.wide,decide_eq_false_iff_not] at small
  unfold count
  omega

theorem offset_nat (hi : i ≤ count b) : (offset i).toNat = i * 2^30 := by
  unfold offset
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold count at hi
  have := b.limit.isLt
  omega

theorem length (hi : i ≤ count b) :
    (left b i).toNat = b.limit.toNat - i * 2^30 := by
  have pos := offset_nat hi
  unfold count at hi
  rw [left,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),pos]

theorem rest (b : BootConfig) : (left b (count b)).toNat = b.limit.toNat % 2^30 := by
  rw [length (Nat.le_refl _),count]
  omega

theorem range (base : Cursor.Range b.limit) (hi : i ≤ count b) :
    Loop.Range b.limit (offset i) (left b i) := by
  refine ⟨base,?_,?_⟩
  · rw [length hi,offset_nat hi]
    unfold count at hi
    omega
  rw [offset_nat hi]
  omega

theorem offset_succ (i : Nat) : offset (i+1) = offset i + 2^30 := by
  rw [offset,Nat.succ_mul,BitVec.ofNat_add]
  rfl

theorem left_succ (b : BootConfig) (i : Nat) :
    left b (i+1) = left b i - 2^30 := by
  rw [left,left,offset_succ,BitVec.sub_sub]

theorem aligned (base : Cursor.Range b.limit) (hi : i ≤ count b) :
    (direct (offset i)).toNat % 2^30 = 0 := by
  rw [(range base hi).address,offset_nat hi]
  omega

theorem more (hi : i < count b) : left b i ≠ 0 := by
  have len := length (Nat.le_of_lt hi)
  unfold count at hi
  intro eq
  rw [eq] at len
  change 0 = _ at len
  omega

theorem selected (base : Cursor.Range b.limit) (small : Cursor.wide b.limit = false)
    (hi : i < count b) : Loop.selected (offset i) (left b i) = .large .third := by
  have bound := count_lt small
  have len := length (Nat.le_of_lt hi)
  have addr := offset_nat (Nat.le_of_lt hi)
  have limit : b.limit.toNat < 2^39 := by unfold count at bound; omega
  have no : ¬(Page.large .fourth).Fits (offset i) (direct (offset i)) (left b i) := by
    intro fits
    have size := (Page.fits_iff.mp fits).1
    change 2^39 ≤ _ at size
    omega
  have yes : (Page.large .third).Fits (offset i) (direct (offset i)) (left b i) := by
    apply Page.fits_iff.mpr
    change 2^30 ≤ _ ∧ _ % 2^30 = 0 ∧ _ % 2^30 = 0
    refine ⟨?_,by omega,aligned base (Nat.le_of_lt hi)⟩
    unfold count at hi
    omega
  rw [Loop.selected,largest,ite_eq_right no,ite_eq_left yes]

theorem index (base : Cursor.Range b.limit) (small : Cursor.wide b.limit = false)
    (hi : i < count b) :
    Check.shiftedAt b.limit (direct (offset i)) &&& 511 = Table.Enter.ord i := by
  have bound := count_lt small
  unfold Check.shiftedAt Check.amount DirectMap.first
  rw [small]
  change (direct (offset i) >>> (30 : Nat)) &&& 511 = BitVec.ofNat 64 i
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    (range base (Nat.le_of_lt hi)).address,offset_nat (Nat.le_of_lt hi),BitVec.toNat_ofNat]
  change ((0xffff800000000000 + i * 2^30) / 2^30 &&& (2^9-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem fits (small : Cursor.wide b.limit = false) (hi : i < count b) :
    Borrow.Encode.Fits (offset i) := by
  have := count_lt small
  constructor <;> rw [offset_nat (Nat.le_of_lt hi)] <;> omega

theorem guard (small : Cursor.wide b.limit = false) (hi : i < count b) :
    Borrow.Encode.guardMask &&& offset i = 0 :=
  (fits small hi).guard

end M0.Runtime.Kspace.Table.Boot.Linear
