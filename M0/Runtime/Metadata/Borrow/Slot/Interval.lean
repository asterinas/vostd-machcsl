import M0.Runtime.Metadata.Borrow.Slot.Proof

/-! Locate a descriptor word in the interval mapped by the permanent
table. The virtual address uses the absolute physical frame number.
The descriptor array starts at the first tracked frame. -/
namespace M0.Runtime.Metadata.Borrow.Slot
open MachCSL M0.Early FrameMeta Allocation

set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

variable {b : BootConfig} {a : PAddr} {j : Nat}

theorem Frame.interval (f : Frame b a) (p : Plan b) (small : b.limit.toNat < 2^39) (hj : j < 8) :
    (va (trackedStart b) 0).toNat ≤ (va a j).toNat ∧
    (va a j).toNat + 8 ≤ (va (trackedStart b) 0).toNat + (Descriptor.amount b).toNat ∧
    (selectedCursor b).tail.toNat + ((va a j).toNat - (va (trackedStart b) 0).toNat) =
      (pa b a j).toNat := by
  obtain ⟨eq,bound⟩ := f.position p
  have hi : a.toNat < b.limit.toNat := f.upper
  have low : (trackedStart b).toNat = trackedBase b.ram := by
    rw [trackedStart,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have shift (x : PAddr) (ok : x.toNat < 2^39) (i : Nat) (lt : i < 8) :
      (va x i).toNat = Setup.metaBase.toNat + x.toNat / 64 + 8 * i := by
    rw [va,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
      show Setup.metaBase.toNat = 0xffffe00000000000 by decide]
    omega
  rw [shift (trackedStart b) (by omega) 0 (by decide),shift a (by omega) j hj,low,
    f.pa_eq p j hj,(Descriptor.sizes p.valid).2.2.2.1,bytesFor,pageCount]
  omega

end M0.Runtime.Metadata.Borrow.Slot
