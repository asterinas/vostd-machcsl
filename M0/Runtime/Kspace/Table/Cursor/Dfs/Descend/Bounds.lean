import M0.Runtime.Kspace.Table.Cursor.Dfs.Descend.Spec

/-! The index lies in the half-open PTE range. Hence the two clipped
endpoints form a nonempty interval within one child's coverage. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris
open Start (Depth Slice)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {s t u v : State} {a z : PAddr}
    {d i : Nat} {x : BitVec 32} {r : Slice} {l : Depth}

theorem limits (parent : r.Valid) (inside : r.first ≤ i) (more : i < r.stop) :
    r.beginOffset.toNat < (i+1)*r.depth.width ∧
    i*r.depth.width < r.endOffset.toNat ∧
    r.endOffset.toNat ≤ r.stop*r.depth.width := by
  have covered := parent.inside
  unfold Start.Slice.first at inside
  unfold Start.Slice.stop Start.Slice.full Start.Slice.extra at more ⊢
  by_cases zero : r.endOffset.toNat % r.depth.width = 0 <;>
    simp only [zero,ite_true,ite_false] at more ⊢ <;>
    cases dep : r.depth <;> rw [dep] at inside more covered zero <;>
    simp only [Start.Depth.width,Start.Depth.bits] at * <;> omega

theorem lowerNat {j : Nat} (small : j ≤ r.stop) (len : r.stop ≤ 512)
    (bound : r.base.toNat + r.stop * r.depth.width < 2^64) :
    (Step.lower r j).toNat = j*r.depth.width + r.base.toNat := by
  have enough := Nat.mul_le_mul_right r.depth.width small
  have width : r.depth.width < 2^64 := by cases r.depth <;> decide +kernel
  rw [Step.lower,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,Start.Depth.word,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt width,
    Nat.mod_eq_of_lt (show j*r.depth.width < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

theorem endpoints (parent : r.Valid) (inside : r.first ≤ i) (more : i < r.stop)
    (bound : r.base.toNat + r.stop * r.depth.width < 2^64) :
    r.low.toNat = r.beginOffset.toNat + r.base.toNat ∧
    r.high.toNat = r.endOffset.toNat + r.base.toNat := by
  have endAt := (limits parent inside more).2.2
  have := parent.ordered
  have low : r.beginOffset + r.base = r.low := BitVec.sub_add_cancel ..
  have high : r.endOffset + r.base = r.high := BitVec.sub_add_cancel ..
  exact ⟨by rw [← low,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)],
    by rw [← high,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]⟩

theorem validChild (parent : r.Valid) (inside : r.first ≤ i) (more : i < r.stop)
    (rank : r.depth.width = 512*l.width)
    (bound : r.base.toNat + r.stop*r.depth.width < 2^64) :
    (child r i l).Valid := by
  obtain ⟨lt,gt,_⟩ := limits parent inside more
  have endAt := (Start.Slice.indices parent).2
  have start := lowerNat (Nat.le_of_lt more) endAt bound
  have finish := lowerNat (show i+1 ≤ r.stop from more) endAt bound
  rw [Nat.add_mul,Nat.one_mul] at lt finish
  obtain ⟨lo,hi⟩ := endpoints parent inside more bound
  have ordered := parent.ordered
  have width : 0 < r.depth.width := by cases r.depth <;> decide +kernel
  have a : (Step.lower r i).toNat ≤ (child r i l).low.toNat ∧
      (child r i l).low.toNat < (child r i l).high.toNat ∧
      (child r i l).high.toNat ≤ (Step.lower r (i+1)).toNat := by
    simp only [child,BitVec.ult_iff_toNat_lt]
    split <;> split <;> omega
  have low : (child r i l).base ≤ (child r i l).low := BitVec.le_def.mpr a.1
  have high : (child r i l).base ≤ (child r i l).high :=
    BitVec.le_def.mpr (by change (Step.lower r i).toNat ≤ _; omega)
  constructor
  · rw [Start.Slice.beginOffset,Start.Slice.endOffset,BitVec.toNat_sub_of_le low,
      BitVec.toNat_sub_of_le high]
    have := BitVec.le_def.mp low
    omega
  · rw [Start.Slice.endOffset,BitVec.toNat_sub_of_le high]
    change _ - (Step.lower r i).toNat ≤ 512 * l.width
    omega

end M0.Runtime.Kspace.Table.Cursor.Dfs.Descend
