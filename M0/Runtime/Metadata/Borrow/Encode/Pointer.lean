import M0.Runtime.Metadata.Borrow.Encode.Spec

/-! Pointer entries set V and clear all three RWX bits, including
before the physical address is decoded. -/
namespace M0.Runtime.Metadata.Borrow.Encode
open MachCSL

theorem pointerFlags {pte child : PAddr} (eq : pte = Encode.encoded child 0) :
    pte &&& 1 = 1 ∧ pte &&& 14 = 0 := by
  have low (k : PAddr) (mask : Encode.addressMask &&& k = 0#64) : Encode.pageBits child &&& k = 0#64 := by
    rw [Encode.pageBits,BitVec.and_assoc,mask,BitVec.and_zero]
  refine ⟨?_,?_⟩ <;>
    rw [eq,Encode.encoded,show Encode.flagBits 0 = 0#64 by decide +kernel,BitVec.zero_or,
      BitVec.add_eq_or_of_and_eq_zero _ _ (low 1 (by decide +kernel)),
      BitVec.and_or_distrib_right,low _ (by decide +kernel),BitVec.zero_or] <;> rfl

end M0.Runtime.Metadata.Borrow.Encode
