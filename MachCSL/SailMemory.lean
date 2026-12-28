import MachCSL.ArchSem.Memory
import MachCSL.SailMonad
import MachCSL.SimpAttr

/-! Relate Sail's byte-vector interface to the bit-vector events in ArchSem V2. -/
namespace MachCSL

variable [platform : Board]

open Sail LeanRV64D LeanRV64D.Functions

@[sail_facts] theorem sail_read_event (kind : AK) (pa : PAddr) (n : Nat) :
    LeanRV64D.ArchSem.sail_mem_read (n := n) (nt := 0) ⟨kind, pa, (), n, 0⟩ =
      (do match ← ArchSem.read kind pa n with
          | .ok (w,t) => pure (.Ok (Sail.bitvec_to_vecbytes w, Sail.bitvec_to_vecbool t))
          | .error e => pure (.Err e)) := by
  apply congrArg (Sail.ArchSem.FreeM.impure (Eff := ArchSem.Event)
    (.inl (.ok (.memRead (ArchSem.request kind pa n)))))
  funext r
  change Except Unit (BitVec (8 * n) × BitVec 0) at r
  cases r <;> rfl

@[sail_facts] theorem sail_write_event (kind : AK) (pa : PAddr) (n : Nat) (v : Vector (BitVec 8) n)
    (tags : Vector Bool 0) :
    LeanRV64D.ArchSem.sail_mem_write ⟨kind, pa, (), n, 0⟩ v tags =
      (do match ← ArchSem.write kind pa n (Sail.vecbytes_to_bitvec v) with
          | .ok () => pure (.Ok none)
          | .error e => pure (.Err e)) := by
  have ht : tags = #v[] := by apply Vector.ext; intro i hi; omega
  subst tags
  apply congrArg (Sail.ArchSem.FreeM.impure (Eff := ArchSem.Event)
    (.inl (.ok (.memWrite (ArchSem.request kind pa n) (Sail.vecbytes_to_bitvec v) 0))))
  funext r
  change Except Unit Unit at r
  cases r <;> rfl

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

@[sail_facts] theorem read_bytes_1 (v : BitVec 8) :
    from_bytes_le (n := 1) (Sail.bitvec_to_vecbytes v) = v := by
  with_unfolding_all change (Sail.BitVec.updateSubrange' 0#8 0 8 (v.extractLsb' 0 8)) = v
  simp only [Sail.BitVec.updateSubrange']
  bv_decide

@[sail_facts] theorem write_bytes_1 (v : BitVec 8) :
    Sail.vecbytes_to_bitvec (to_bytes_le (n := 1) v) = v := by
  with_unfolding_all change (0#8 ||| ((v.extractLsb' 0 8).zeroExtend 8 <<< (0 : Nat))) = v
  bv_decide

@[sail_facts] theorem read_bytes_2 (v : BitVec 16) :
    from_bytes_le (n := 2) (Sail.bitvec_to_vecbytes v) = v := by
  with_unfolding_all change (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' 0#16 0 8 (v.extractLsb' 0 8)) 8 8 (v.extractLsb' 8 8)) = v
  simp only [Sail.BitVec.updateSubrange']
  bv_decide

@[sail_facts] theorem write_bytes_2 (v : BitVec 16) :
    Sail.vecbytes_to_bitvec (to_bytes_le (n := 2) v) = v := by
  with_unfolding_all change ((0#16 ||| ((v.extractLsb' 0 8).zeroExtend 16 <<< (0 : Nat))) ||| ((v.extractLsb' 8 8).zeroExtend 16 <<< (8 : Nat))) = v
  bv_decide

@[sail_facts] theorem read_bytes_4 (v : BitVec 32) :
    from_bytes_le (n := 4) (Sail.bitvec_to_vecbytes v) = v := by
  with_unfolding_all change (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' 0#32 0 8 (v.extractLsb' 0 8)) 8 8 (v.extractLsb' 8 8)) 16 8 (v.extractLsb' 16 8)) 24 8 (v.extractLsb' 24 8)) = v
  simp only [Sail.BitVec.updateSubrange']
  bv_decide

@[sail_facts] theorem write_bytes_4 (v : BitVec 32) :
    Sail.vecbytes_to_bitvec (to_bytes_le (n := 4) v) = v := by
  have h : to_bytes_le (n := 4) v =
      #v[v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8] := by
    apply Vector.ext
    intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> with_unfolding_all rfl
  rw [h]
  with_unfolding_all change ((((0#32 ||| ((v.extractLsb' 0 8).zeroExtend 32 <<< (0 : Nat))) ||| ((v.extractLsb' 8 8).zeroExtend 32 <<< (8 : Nat))) ||| ((v.extractLsb' 16 8).zeroExtend 32 <<< (16 : Nat))) ||| ((v.extractLsb' 24 8).zeroExtend 32 <<< (24 : Nat))) = v
  bv_decide

@[sail_facts] theorem read_bytes_8 (v : BitVec 64) :
    from_bytes_le (n := 8) (Sail.bitvec_to_vecbytes v) = v := by
  with_unfolding_all change (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' 0#64 0 8 (v.extractLsb' 0 8)) 8 8 (v.extractLsb' 8 8)) 16 8 (v.extractLsb' 16 8)) 24 8 (v.extractLsb' 24 8)) 32 8 (v.extractLsb' 32 8)) 40 8 (v.extractLsb' 40 8)) 48 8 (v.extractLsb' 48 8)) 56 8 (v.extractLsb' 56 8)) = v
  simp only [Sail.BitVec.updateSubrange']
  bv_decide

@[sail_facts] theorem write_bytes_8 (v : BitVec 64) :
    Sail.vecbytes_to_bitvec (to_bytes_le (n := 8) v) = v := by
  have h : to_bytes_le (n := 8) v =
      #v[v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
      v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8] := by
    apply Vector.ext
    intro i hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> with_unfolding_all rfl
  rw [h]
  with_unfolding_all change ((((((((0#64 ||| ((v.extractLsb' 0 8).zeroExtend 64 <<< (0 : Nat))) ||| ((v.extractLsb' 8 8).zeroExtend 64 <<< (8 : Nat))) ||| ((v.extractLsb' 16 8).zeroExtend 64 <<< (16 : Nat))) ||| ((v.extractLsb' 24 8).zeroExtend 64 <<< (24 : Nat))) ||| ((v.extractLsb' 32 8).zeroExtend 64 <<< (32 : Nat))) ||| ((v.extractLsb' 40 8).zeroExtend 64 <<< (40 : Nat))) ||| ((v.extractLsb' 48 8).zeroExtend 64 <<< (48 : Nat))) ||| ((v.extractLsb' 56 8).zeroExtend 64 <<< (56 : Nat))) = v
  bv_decide

end MachCSL
