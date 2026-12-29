import M0.Runtime.FrameAllocator.Chunk.Spec

/-! Natural-number interpretation of the block loop. The selected
block strictly decreases the byte count and preserves the exact
end address. A nonempty remainder is another admissible range. -/
namespace M0.Runtime.FrameAllocator.Chunk
open MachCSL
open Buddy (order chunkBytes)

variable {lo bytes : PAddr}

structure Progress (lo bytes : PAddr) : Prop where
  size : (length lo bytes).toNat = chunkBytes (order lo bytes)
  step : (following lo bytes).toNat = lo.toNat + chunkBytes (order lo bytes)
  exactEnd : (following lo bytes).toNat + (rest lo bytes).toNat = lo.toNat + bytes.toNat
  decrease : (rest lo bytes).toNat < bytes.toNat
  more : rest lo bytes ≠ 0 → Buddy.Range (following lo bytes) (rest lo bytes)

theorem progress (range : Buddy.Range lo bytes) : Progress lo bytes := by
  have fits := range.fits
  have bound := range.bound
  have sz := Buddy.size_nat range.capacity
  change (length lo bytes).toNat = _ at sz
  have positive : 0 < chunkBytes (order lo bytes) := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  have room : length lo bytes ≤ bytes := show (length lo bytes).toNat ≤ bytes.toNat by omega
  have left : (rest lo bytes).toNat = bytes.toNat - (length lo bytes).toNat :=
    BitVec.toNat_sub_of_le room
  have step : (following lo bytes).toNat = lo.toNat + chunkBytes (order lo bytes) := by
    rw [following,BitVec.toNat_add_of_lt (by omega)]
    omega
  refine ⟨sz,step,by omega,by omega,?_⟩
  intro nonzero
  have nz : (rest lo bytes).toNat ≠ 0 := fun eq => nonzero (BitVec.eq_of_toNat_eq (by exact eq))
  have aligned := range.aligned
  have multiple := range.multiple
  have div : chunkBytes (order lo bytes) % 4096 = 0 := Nat.mul_mod_left _ _
  exact ⟨by omega,by omega,by omega,by omega,fun eq => by
    rw [eq] at step
    change 0 = _ at step
    omega⟩

end M0.Runtime.FrameAllocator.Chunk
