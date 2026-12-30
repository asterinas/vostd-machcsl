import M0.Runtime.Kspace.Table.AllocEntry.Spec

/-! Return interface for the constructor loop. Keep the caller's save
area, the unmodified parent descriptor fields and the active CPU-local
preemption counter independent of the child allocator implementation. -/
namespace M0.Runtime.Kspace.Table.AllocEntry
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

def Protected (b : BootConfig) (root : PAddr) (d : Nat) (q : PAddr) (width : Nat) :=
  ((physical (top d)).toNat + 32 ≤ q.toNat ∧
    q.toNat + width ≤ initStackPA.toNat + initStackSize) ∨
  ((Slot.pa b root 0).toNat + 2 ≤ q.toNat ∧
    q.toNat + width ≤ (Slot.pa b root 0).toNat + 64) ∨
  (q = physical KA.preemptInfo ∧ width = 4)

structure Returned (b : BootConfig) (s t : State) (root a : PAddr) (d : Nat)
    (n : BitVec 16) : Prop where
  tag : t.regs.get 10 = 1
  value : t.regs.get 11 = Slot.va a 0
  restored : Restored s.regs t.regs
  child : Slot.Frame b a
  distinct : a ≠ root
  flag : Has t.mem (Slot.pa b a 0 + 4) 1
  count : Word t.mem (Slot.pa b root 0) 2 (n+1)
  frame : PadIntegral.Read imageBank t.mem (top d) 8 (Slot.va root 0)
  space : Walk.StackSpace t.mem
  shape : Shape s.mem t.mem
  keep : ∀ {q width x}, Word s.mem q width x → Protected b root d q width →
    Word t.mem q width x

end M0.Runtime.Kspace.Table.AllocEntry
