import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Geometry

/-! The same-level loop and its stopping condition. Only a 2 MiB
run can leave work for another descent. The base-page run is exact. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

theorem index (base : Cursor.Range b.limit) (hi : i ≤ slots b) :
    Check.shiftedLevel (tailPage b) (direct (pos b i)) &&& 511 = Table.Enter.ord i := by
  have addr := (range base hi).address
  rw [posNat hi] at addr
  have num := bound b
  apply BitVec.eq_of_toNat_eq
  unfold tailPage at addr ⊢
  split <;> rename_i medium
  · rw [ite_eq_left medium] at addr
    change (direct (pos b i)).toNat = _ + (_ + i * 2^21) at addr
    change (((direct (pos b i)) >>> (21 : Nat)) &&& 511).toNat = (BitVec.ofNat 64 i).toNat
    rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,addr,BitVec.toNat_ofNat,
      show (511 : PAddr).toNat = 2^9-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [ite_eq_right medium] at addr
  change (direct (pos b i)).toNat = _ + (_ + i * 4096) at addr
  change (((direct (pos b i)) >>> (12 : Nat)) &&& 511).toNat = (BitVec.ofNat 64 i).toNat
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,addr,BitVec.toNat_ofNat,
    show (511 : PAddr).toNat = 2^9-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem aligned (base : Cursor.Range b.limit) (hi : i ≤ slots b) :
    (direct (pos b i)).toNat % (tailPage b).width = 0 := by
  rw [(range base hi).address,posNat hi]
  rcases width b with h|h <;> rw [h] <;> omega

theorem inside (base : Cursor.Range b.limit) (hi : i < slots b) :
    Forward.Inside.index (tailPage b) (direct (pos b i)) ≠ 0 := by
  rw [Forward.Inside.index,Install.advanceAlignedAt (aligned base (Nat.le_of_lt hi)),← succ,index base hi]
  intro eq
  have n := congrArg BitVec.toNat eq
  rw [Table.Enter.ord,BitVec.toNat_ofNat] at n
  have num := bound b
  change _ = 0 at n
  omega

theorem more (base : Cursor.Range b.limit) (hi : i < slots b) :
    left b i ≠ 0 ∧ Loop.selected (pos b i) (left b i) = tailPage b := by
  have le := Nat.le_of_lt hi
  have addr := posNat le
  have remain := (range base le).account
  have va := (range base le).address
  have a : (left b i).toNat < 2^30 := by unfold count at addr; omega
  have len : (tailPage b).width ≤ (left b i).toNat := by
    have ok := fitsEnd hi
    rw [Nat.succ_mul] at ok
    omega
  have align (h : 2^21 ≤ (left b i).toNat) :
      (pos b i).toNat % 2^21 = 0 ∧ (direct (pos b i)).toNat % 2^21 = 0 := by
    have med : 2^21 ≤ b.limit.toNat % 2^30 := by unfold count at addr; omega
    rw [tailPage,ite_eq_left med] at addr
    change _ = _ + i * 2^21 at addr
    omega
  rw [selectSmaller a align]
  refine ⟨?_,?_⟩
  · intro non
    rw [non] at len
    change _ ≤ 0 at len
    rcases width b with h|h <;> omega
  unfold tailPage at len ⊢
  split
  · rename_i yes
    rw [ite_eq_left (show 2^21 ≤ b.limit.toNat % 2^30 by unfold count at addr; omega)]
  rename_i no
  rw [ite_eq_right (show ¬ 2^21 ≤ b.limit.toNat % 2^30 by
    intro med
    rw [ite_eq_left med] at len
    exact no len)]

def residue (b : BootConfig) :=
  if 2^21 ≤ b.limit.toNat % 2^30 then b.limit.toNat % 2^21 else 0

theorem endFacts (base : Cursor.Range b.limit) :
    (left b (slots b)).toNat = residue b ∧
      (left b (slots b) ≠ 0 → tailPage b = .large .second ∧
        Loop.selected (pos b (slots b)) (left b (slots b)) = .base) := by
  have acct := (range base (Nat.le_refl (slots b))).account
  rw [posNat (Nat.le_refl _),count] at acct
  have eq : (left b (slots b)).toNat = residue b := by
    have align := base.aligned
    generalize (left b (slots b)).toNat = n at acct ⊢
    unfold slots tailPage at acct
    unfold residue
    split at acct
    · change _ + b.limit.toNat % 2^30 / 2^21 * 2^21 + n = _ at acct
      rw [ite_eq_left (by assumption)]
      omega
    change _ + b.limit.toNat % 2^30 / 4096 * 4096 + n = _ at acct
    rw [ite_eq_right (by assumption)]
    omega
  refine ⟨eq,?_⟩
  intro nonzero
  have ne : (left b (slots b)).toNat ≠ 0 := fun h => nonzero (BitVec.eq_of_toNat_eq h)
  unfold residue at eq
  split at eq
  case isFalse => contradiction
  rename_i med
  rw [tailPage,ite_eq_left med,selectSmaller (by omega) (by intro; omega),ite_eq_right (by omega)]
  exact ⟨rfl,rfl⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
