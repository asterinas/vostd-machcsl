import M0.Runtime.Format.KernelFields.Static

/-! The read interval is the page-rounded image used by the constructor.
Its length is computed from the linked kernel symbols. -/
namespace M0.Runtime.KernelFields
open MachCSL

abbrev containsVA (va : PAddr) : Prop :=
  KA.kernelBase.toNat ≤ va.toNat ∧ va.toNat < KA.kernelBase.toNat + length.toNat

end M0.Runtime.KernelFields
