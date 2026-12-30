import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Child

/-! The last 4 KiB run starts at the first slot of a new table.
Its size is strictly less than a full table and every advance,
including the last one, stays inside the table. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

variable {i : Nat}

def childSlots (b : BootConfig) := residue b / 4096
def childPos (b : BootConfig) (i : Nat) := pos b (slots b) + BitVec.ofNat 64 (i*4096)
def childLeft (b : BootConfig) (i : Nat) := left b (slots b) - BitVec.ofNat 64 (i*4096)

theorem childBound (b : BootConfig) : childSlots b < 512 := by
  unfold childSlots residue
  split <;> omega

theorem childSize (base : Cursor.Range b.limit) : childSlots b * 4096 = residue b := by
  have align := base.aligned
  unfold childSlots residue
  split <;> omega

theorem childPositive (base : Cursor.Range b.limit) (more : residue b ≠ 0) : 1 ≤ childSlots b := by
  have eq := childSize base
  omega

theorem childSucc (b : BootConfig) (i : Nat) :
    childPos b (i+1) = childPos b i + Page.base.word ∧
    childLeft b (i+1) = childLeft b i - Page.base.word := by
  simp only [childPos,childLeft,Nat.succ_mul,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_sub]
  exact ⟨rfl,rfl⟩

theorem childNat (base : Cursor.Range b.limit) (hi : i ≤ childSlots b) :
    (childPos b i).toNat = (pos b (slots b)).toNat + i*4096 ∧
    (childLeft b i).toNat + i*4096 = residue b := by
  have bound := childBound b
  have remain := (endFacts base).1
  have fit := childSize base
  have sum := (range base (Nat.le_refl (slots b))).account
  have high := base.high
  rw [childPos,childLeft,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i*4096 < 2^64 by omega)]
  rw [Nat.mod_eq_of_lt (by omega),show 2^64 - i * 4096 + (left b (slots b)).toNat =
    ((left b (slots b)).toNat - i * 4096) + 2^64 by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem childRange (base : Cursor.Range b.limit) (hi : i ≤ childSlots b) :
    Loop.Range b.limit (childPos b i) (childLeft b i) := by
  have rem := (endFacts base).1
  obtain ⟨start,size⟩ := childNat base hi
  have prior := range base (Nat.le_refl (slots b))
  have sum := prior.account
  have align := prior.aligned
  exact ⟨base,by omega,by omega⟩

theorem childAligned (base : Cursor.Range b.limit) (hi : i ≤ childSlots b) :
    (direct (childPos b i)).toNat % Page.base.width = 0 := by
  have prior := childRange base hi
  have align := prior.aligned
  rw [prior.address]
  change _ % 4096 = 0
  omega

theorem childIndex (base : Cursor.Range b.limit) (more : residue b ≠ 0) (hi : i ≤ childSlots b) :
    Check.shiftedLevel .base (direct (childPos b i)) &&& 511 = Table.Enter.ord i := by
  have align := aligned base (Nat.le_refl (slots b))
  rw [tailPage,ite_eq_left (medium more),(range base (Nat.le_refl (slots b))).address] at align
  change _ % 2^21 = 0 at align
  have bound := childBound b
  change (direct (childPos b i) >>> (12 : Nat)) &&& 511 = BitVec.ofNat 64 i
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
    show (511 : PAddr).toNat = 2^9-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    (childRange base hi).address,(childNat base hi).1]
  omega

theorem childInside (base : Cursor.Range b.limit) (more : residue b ≠ 0) (hi : i < childSlots b) :
    Forward.Inside.index .base (direct (childPos b i)) ≠ 0 := by
  rw [Forward.Inside.index,Install.advanceAlignedAt (childAligned base (Nat.le_of_lt hi)),
    ← (childSucc b i).1,childIndex base more hi]
  intro eq
  have n := congrArg BitVec.toNat eq
  rw [Table.Enter.ord,BitVec.toNat_ofNat] at n
  have num := childBound b
  change _ = 0 at n
  omega

theorem childMore (base : Cursor.Range b.limit) (hi : i < childSlots b) :
    childLeft b i ≠ 0 ∧ Loop.selected (childPos b i) (childLeft b i) = .base := by
  have rem := (childNat base (Nat.le_of_lt hi)).2
  have size := childSize base
  have bound := childBound b
  rw [selectSmaller (by omega) (by intro; omega),ite_eq_right (by omega)]
  refine ⟨?_,rfl⟩
  intro h
  rw [h] at rem
  change 0 + _ = _ at rem
  omega

theorem childEnd (base : Cursor.Range b.limit) :
    childLeft b (childSlots b) = 0 ∧ childPos b (childSlots b) = b.limit := by
  have rem := (childNat base (Nat.le_refl (childSlots b))).2
  have size := childSize base
  have sum := (childRange base (Nat.le_refl (childSlots b))).account
  constructor
  · apply BitVec.eq_of_toNat_eq
    change _ = 0
    omega
  apply BitVec.eq_of_toNat_eq
  omega

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
