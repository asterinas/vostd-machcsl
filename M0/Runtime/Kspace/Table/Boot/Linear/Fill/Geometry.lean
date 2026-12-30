import M0.Runtime.Kspace.Table.Boot.Linear.Follow

/-! After the first descent, all consecutive leaves of the selected
size fit in a single table. The first unused slot is strictly below 512
even at the largest possible remainder. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

def slots (b : BootConfig) := b.limit.toNat % 2^30 / (tailPage b).width
def pos (b : BootConfig) (i : Nat) : PAddr :=
  BitVec.ofNat 64 (count b * 2^30 + i * (tailPage b).width)
def left (b : BootConfig) (i : Nat) := b.limit - pos b i

def table (b : BootConfig) (word : PAddr) : Nat → Bytes
  | 0 => fun _ => 0
  | i+1 => Install.page (table b word i) i (pos b i) word

theorem slot (b : BootConfig) (word : PAddr) (i k : Nat) :
    Table.Enter.selected (table b word i) k =
      if k < i then PageEntry.value (pos b k) (Leaf.byte word) else 0 := by
  induction i with
  | zero => exact Table.Enter.selectedZero _
  | succ i ih =>
    rw [table,Install.page,PTE.Write.selected,ih]
    by_cases eq : k = i
    · subst k
      rw [ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self i)]
    simp only [ite_eq_right eq,show k < i+1 ↔ k < i by omega]

theorem bound (b : BootConfig) : slots b < 512 := by
  unfold slots tailPage
  split
  · change _ / 2^21 < 512
    omega
  change _ / 4096 < 512
  omega

theorem positive (base : Cursor.Range b.limit) (rest : b.limit.toNat % 2^30 ≠ 0) :
    1 ≤ slots b := by
  have := base.aligned
  unfold slots tailPage
  split
  · change 1 ≤ _ / 2^21
    omega
  change 1 ≤ _ / 4096
  omega

theorem width (b : BootConfig) : (tailPage b).width = 2^21 ∨ (tailPage b).width = 4096 := by
  unfold tailPage
  split <;> decide +kernel

theorem fitsEnd (hi : i ≤ slots b) :
    count b * 2^30 + i * (tailPage b).width ≤ b.limit.toNat := by
  unfold count
  unfold slots at hi
  rcases width b with h|h <;> rw [h] at hi ⊢ <;> omega

theorem posNat (hi : i ≤ slots b) :
    (pos b i).toNat = count b * 2^30 + i * (tailPage b).width := by
  rw [pos,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (fitsEnd hi) b.limit.isLt)]

theorem range (base : Cursor.Range b.limit) (hi : i ≤ slots b) :
    Loop.Range b.limit (pos b i) (left b i) := by
  have low := fitsEnd hi
  have ok := posNat hi
  refine ⟨base,?_,?_⟩
  · rw [left,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    omega
  rw [ok]
  rcases width b with h|h <;> rw [h] <;> omega

theorem fits (small : Cursor.wide b.limit = false) (hi : i ≤ slots b) :
    Borrow.Encode.Fits (pos b i) := by
  have low := count_lt small
  have num := bound b
  constructor <;> rw [posNat hi] <;> rcases width b with h|h <;> rw [h] <;> omega

theorem succ (b : BootConfig) (i : Nat) : pos b (i+1) = pos b i + (tailPage b).word := by
  rw [pos,pos,Nat.succ_mul,←Nat.add_assoc,BitVec.ofNat_add,Page.word]

theorem leftSucc (b : BootConfig) (i : Nat) : left b (i+1) = left b i - (tailPage b).word := by
  rw [left,left,succ,BitVec.sub_sub]

theorem zero (b : BootConfig) : pos b 0 = offset (count b) := by
  simp only [pos,Nat.zero_mul,Nat.add_zero,offset]

theorem first (b : BootConfig) : pos b 1 = tailEnd b ∧ left b 1 = tailLeft b ∧
    ∀ word, table b word 1 = tailTable b word := by
  constructor
  · rw [succ b 0,zero,tailEnd]
  constructor
  · rw [leftSucc b 0,left,zero,tailLeft,Linear.left]
  intro word
  rw [table,table,zero,tailTable]

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
