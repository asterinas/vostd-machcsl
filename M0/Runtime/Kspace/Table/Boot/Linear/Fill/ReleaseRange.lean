import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Follow
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Geometry

/-! The last pointer covers exactly the part after the complete GiB
leaves. The release scan rounds this interval up to a number of slots. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

open Cursor.Dfs
open Cursor.Dfs.Start (Slice)

def subrange (b : BootConfig) := Descend.child (Cursor.Dfs.slice b.limit) (count b) .second

theorem lastEntry (base : Cursor.Range b.limit) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) : (Cursor.Dfs.slice b.limit).stop = count b + 1 := by
  rw [(releaseBounds base small).2,ite_eq_right rest]

theorem fitsFrame {pa : PAddr} (fr : Slot.Frame b pa) (small : Cursor.wide b.limit = false) :
    Encode.Fits pa := by
  have h := BitVec.lt_def.mp fr.upper
  simp only [Cursor.wide,decide_eq_false_iff_not] at small
  exact ⟨by omega,fr.aligned⟩

theorem midDepth (small : Cursor.wide b.limit = false) :
    (Cursor.Dfs.slice b.limit).depth.width = 512 * Cursor.Dfs.Start.Depth.second.width := by
  rw [Cursor.Dfs.slice,ite_eq_right (by simp only [small,Bool.false_eq_true,not_false_eq_true])]
  rfl

theorem subrangeOffsets (p : Plan b) (cov : Descriptor.covered b)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0) :
    (subrange b).beginOffset.toNat = 0 ∧
      (subrange b).endOffset.toNat = b.limit.toNat % 2^30 := by
  have base := Cursor.Range.ofPlan p cov
  have first := (releaseBounds base small).1
  have last := lastEntry base small rest
  have valid := sliceValid base
  have top := (Slice.indices valid).2
  have bound := sliceBound p cov
  have ends := Descend.endpoints valid (i := count b) (by omega) (by omega) bound
  have start := Descend.lowerNat (j := count b) (by omega) top bound
  have finish := Descend.lowerNat (j := count b + 1) (by omega) top bound
  have off := Cursor.Dfs.offset base
  have width : (Cursor.Dfs.slice b.limit).depth.width = 2^30 := midDepth small
  have lo : (Cursor.Dfs.slice b.limit).low = (Cursor.Dfs.slice b.limit).base := by
    simp only [Cursor.Dfs.slice,Cursor.Lock.subtreeBase,small,Bool.false_eq_true,ite_false]
  have q : count b = b.limit.toNat / 2^30 := rfl
  simp only [small,Bool.false_eq_true,ite_false,Nat.zero_add] at off
  have topEq := ends.2
  rw [off] at topEq
  rw [width] at start finish
  have low : (Step.lower (Cursor.Dfs.slice b.limit) (count b)).ult (Cursor.Dfs.slice b.limit).low = false := by
    rw [lo,Bool.eq_false_iff,ne_eq,BitVec.ult_iff_toNat_lt]
    omega
  have high : (Cursor.Dfs.slice b.limit).high.ult (Step.lower (Cursor.Dfs.slice b.limit) (count b + 1)) = true := by
    rw [BitVec.ult_iff_toNat_lt]
    omega
  have le : Step.lower (Cursor.Dfs.slice b.limit) (count b) ≤ (Cursor.Dfs.slice b.limit).high :=
    BitVec.le_def.mpr (by omega)
  simp only [subrange,Slice.beginOffset,Slice.endOffset,Descend.child,low,high,
    Bool.false_eq_true,ite_false,ite_true,BitVec.sub_self,BitVec.toNat_sub_of_le le]
  exact ⟨rfl,by omega⟩

theorem subrangeSlots (p : Plan b) (cov : Descriptor.covered b)
    (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0) :
    (subrange b).first = 0 ∧ (subrange b).stop =
      b.limit.toNat % 2^30 / 2^21 + if b.limit.toNat % 2^21 = 0 then 0 else 1 := by
  obtain ⟨lo,hi⟩ := subrangeOffsets p cov small rest
  rw [Slice.first,lo,Nat.zero_div,Slice.stop,Slice.full,Slice.extra,hi,
    show (subrange b).depth.width = 2^21 by rfl,
    Nat.mod_mod_of_dvd _ (by decide : 2^21 ∣ (2^30:Nat))]
  exact ⟨rfl,rfl⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
