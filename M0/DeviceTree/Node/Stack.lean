import M0.DeviceTree.Node.Rules

/-! Eight-byte stack slots at arbitrary aligned offsets within the
published initial stack. Offsets are relative to its low address. -/

namespace M0.Runtime.Node.Stack
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay

def addr (sp : Nat) := KA.sp - 0x4000 + BitVec.ofNat 64 sp

structure Slot (sp : Nat) : Prop where
  valid : legal (addr sp) 8 localBank = true
  covered : (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical (addr sp)) 8 = true
  index : (Span.mk initStackPA initStackSize (fun _ => 0)).offset (physical (addr sp)) = sp

theorem slot (sp : Nat) (al : sp % 8 = 0) (hi : sp+8 ≤ initStackSize) : Slot sp := by
  have fixed :
      0xffffffff80200000 ≤ (KA.sp - 0x4000).toNat ∧
      (KA.sp - 0x4000).toNat + initStackSize ≤ 0xffffffff80400000 ∧
      (KA.sp - 0x4000).toNat = 0xffffffff00000000 + initStackPA.toNat ∧
      initStackPA.toNat % 8 = 0 ∧ localBank.base = initStackPA.toNat ∧
      initStackPA.toNat + initStackSize ≤ localBank.limit := by decide +kernel
  have v : (addr sp).toNat = (KA.sp - 0x4000).toNat + sp := by
    rw [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have p : (physical (addr sp)).toNat = initStackPA.toNat + sp := by
    rw [physical, ite_eq_left (by omega), phys, BitVec.toNat_sub]
    change (2^64 - 0xffffffff00000000 + (addr sp).toNat)%(2^64) = _
    omega
  constructor
  · simp only [legal, mapped, ite_eq_left (show 0xffffffff80200000 ≤ (addr sp).toNat by omega),
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, RamBank.contains]
    omega
  · simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · simp [Span.offset, p]

theorem plus (sp n : Nat) : addr sp + BitVec.ofNat 64 n = addr (sp+n) := by
  rw [addr, addr, BitVec.ofNat_add, BitVec.add_assoc]

theorem minus {sp n : Nat} (h : n ≤ sp) :
    addr sp + (-BitVec.ofNat 64 n) = addr (sp-n) := by
  rw [show addr sp = addr (sp-n) + BitVec.ofNat 64 n by
    rw [plus, Nat.sub_add_cancel h], BitVec.add_assoc]
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

end M0.Runtime.Node.Stack
