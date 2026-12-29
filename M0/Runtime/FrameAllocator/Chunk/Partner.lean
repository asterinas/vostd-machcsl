import M0.Runtime.FrameAllocator.Chunk.Arithmetic
import M0.Runtime.FrameAllocator.Buddy.Block

/-! A candidate coalescing partner below the current address is the
left half of an aligned pair. It cannot be a chunk previously chosen
by the greedy splitter on this interval, or on any earlier interval
separated from this one by even a single reserved byte. -/
namespace M0.Runtime.FrameAllocator.Chunk
open MachCSL
open Buddy (order buddyAddr chunkBytes)

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

variable {a lo bytes old : PAddr} {k : Nat}

theorem power (k : Nat) : chunkBytes k = 2^(k+12) := by
  rw [Nat.pow_add]
  rfl

theorem double (k : Nat) : chunkBytes (k+1) = chunkBytes k + chunkBytes k := by
  rw [power,power,Nat.add_right_comm,Nat.pow_succ,Nat.mul_two]

theorem divides {n : Nat} (h : k ≤ n) : chunkBytes k ∣ chunkBytes n := by
  rw [power,power]
  exact Nat.pow_dvd_pow 2 (by omega)

theorem chunkPos (k : Nat) : 0 < chunkBytes k := by
  rw [power]
  exact Nat.pow_pos (by decide)

private theorem aligned_half {a : Nat} (aligned : a % chunkBytes k = 0) :
    a % chunkBytes (k+1) = 0 ∨ a % chunkBytes (k+1) = chunkBytes k := by
  have div : chunkBytes k ∣ a % chunkBytes (k+1) := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (divides (Nat.le_succ _)),aligned]
  have lt := Nat.mod_lt a (chunkPos (k+1))
  have step := double k
  by_cases zero : a % chunkBytes (k+1) = 0
  · exact .inl zero
  have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero zero) div
  have sub := Nat.dvd_sub div (Nat.dvd_refl (chunkBytes k))
  by_cases same : a % chunkBytes (k+1) = chunkBytes k
  · exact .inr same
  have high := Nat.le_of_dvd (show 0 < a % chunkBytes (k+1) - chunkBytes k by omega) sub
  omega

theorem leftHalf (small : k < 32) (aligned : lo.toNat % chunkBytes k = 0)
    (peer : a = buddyAddr lo k) (lt : a < lo) :
    a.toNat + chunkBytes k = lo.toNat ∧ a.toNat % chunkBytes (k+1) = 0 := by
  have size := Buddy.size_nat small
  have common : a.toNat / chunkBytes (k+1) = lo.toNat / chunkBytes (k+1) := by
    rw [peer,buddyAddr,BitVec.toNat_xor,size,power (k+1),Nat.xor_div_two_pow,
      ← power (k+1),Nat.div_eq_of_lt (show chunkBytes k < chunkBytes (k+1) by
        rw [double]; have := chunkPos k; omega),Nat.xor_zero]
  have also : a.toNat % chunkBytes k = 0 := by
    rw [peer,buddyAddr,BitVec.toNat_xor,size,power,Nat.xor_mod_two_pow,
      ← power,aligned,Nat.mod_self,Nat.xor_zero]
  have left := Nat.mod_add_div a.toNat (chunkBytes (k+1))
  have right := Nat.mod_add_div lo.toNat (chunkBytes (k+1))
  rw [common] at left
  have first := aligned_half also
  have second := aligned_half aligned
  rw [BitVec.lt_def] at lt
  omega

theorem cannotMerge (earlier : Buddy.Range a old) (current : Buddy.Range lo bytes)
    (same : order a old = order lo bytes)
    (lt : a < lo)
    (endpoint : a.toNat + old.toNat < lo.toNat ∨
      a.toNat + old.toNat = lo.toNat + bytes.toNat) :
    a ≠ buddyAddr lo (order lo bytes) := by
  intro peer
  obtain ⟨touch,aligned⟩ := leftHalf current.capacity current.alignedChunk peer lt
  have before := earlier.fits
  rw [same] at before
  have now := current.fits
  have large : chunkBytes (order lo bytes+1) ≤ old.toNat := by
    rw [double]
    omega
  have le := earlier.largest large aligned
  omega

end M0.Runtime.FrameAllocator.Chunk
