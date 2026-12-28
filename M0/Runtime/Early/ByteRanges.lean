import M0.Runtime.Early.EarlyMemory

/-! Byte-range facts shared by table writers and stack proofs. -/
namespace M0.Early
open MachCSL

theorem readBack (xs : Bytes) (off n : Nat) (v : BitVec (8*n)) :
    read (write xs off n v) off n = v := by
  apply bv_eq_of_bytes
  intro j hj
  rw [nth_read _ _ _ _ hj, write, ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem readDisjoint (xs : Bytes) (off w k n : Nat) (v : BitVec (8*w))
    (h : off+w ≤ k ∨ k+n ≤ off) :
    read (write xs off w v) k n = read xs k n := by
  apply bv_eq_of_bytes
  intro j hj
  rw [nth_read _ _ _ _ hj, write, ite_eq_right (by omega), nth_read _ _ _ _ hj]

end M0.Early
