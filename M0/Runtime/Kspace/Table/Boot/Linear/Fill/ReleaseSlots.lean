import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Pages
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ReleaseRange

/-! The reverse scan at level two visits a possible child first,
then exactly the prefix of complete 2 MiB leaves. The immediate
descent uses slot zero and has no such prefix. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

def middlePage (b : BootConfig) (r : FreeRAM) (a word : PAddr) :=
  if 2^21 ≤ b.limit.toNat % 2^30 then activeTable b r a word else nestedTable b r a

theorem middleSlots (med : 2^21 ≤ b.limit.toNat % 2^30) :
    slots b = b.limit.toNat % 2^30 / 2^21 := by
  rw [slots,tailPage,ite_eq_left med]
  rfl

theorem midLeaves (word : PAddr) (r : FreeRAM) (a : PAddr) (small : Cursor.wide b.limit = false) :
    Release.Scan.Leaves (middlePage b r a word) (b.limit.toNat % 2^30 / 2^21) := by
  intro i hi
  have med : 2^21 ≤ b.limit.toNat % 2^30 := by omega
  rw [← middleSlots med] at hi
  have old : Table.Enter.selected (middlePage b r a word) i =
      Table.Enter.selected (table b word (slots b)) i := by
    rw [middlePage,ite_eq_left med,activeTable]
    split
    · rfl
    rw [linkedSlot,ite_eq_right (Nat.ne_of_lt hi)]
  rw [old,slot,ite_eq_left hi]
  exact flagsLeaf word (decodePage (fits small (Nat.le_of_lt hi)) (Leaf.byte word)).2

theorem midSlot (word : PAddr) (r : FreeRAM) (a : PAddr) (_small : Cursor.wide b.limit = false)
    (ne : b.limit.toNat % 2^21 ≠ 0) :
    Table.Enter.selected (middlePage b r a word) (b.limit.toNat % 2^30 / 2^21) =
      Encode.encoded (nestedPage b r a) 0 := by
  unfold middlePage
  split
  next med =>
    have more : residue b ≠ 0 := by rw [residue,ite_eq_left med]; exact ne
    rw [← middleSlots med,activeTable,ite_eq_right more,linkedSlot,ite_eq_left rfl]
    rfl
  next short =>
    rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge short),nestedTable,AllocEntry.Install.updated,
      ← PTE.Write.updated,PTE.Write.selected,ite_eq_left rfl]
    rfl

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
