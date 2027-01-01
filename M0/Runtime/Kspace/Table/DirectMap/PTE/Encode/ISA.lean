import M0.Runtime.Metadata.Borrow.Captured.Extensions
import M0.Runtime.Format.KernelFields.Static

/-! The encoder itself reads only the extension bits. The table
constructor also carries the live inputs of the later kernel mapping,
including the physical load offset, across its allocations. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Encode
open MachCSL M0.Early Metadata.Borrow Allocation
open Report (Word)

structure ExtensionBits (m : Memory) (word : PAddr) : Prop where
  armed : Word m (KA.highPA KA.isaExtensions + 16) 4 2
  mask : Word m (KA.highPA KA.isaExtensions + 8) 8 word

theorem ExtensionBits.ofExtensions (h : Captured.Extensions m) :
    ∃ word, ExtensionBits m word := by
  obtain ⟨x,w⟩ := h.mask
  exact ⟨x,h.ready,w⟩

structure ISA (m : Memory) (word : PAddr) : Prop extends ExtensionBits m word where
  kernel : KernelFields m

namespace ISA

variable {m n : Memory} {word a : PAddr} {k : Nat}

inductive Cell : PAddr → Nat → Prop where
  | armed : Cell (KA.highPA KA.isaExtensions + 16) 4
  | mask : Cell (KA.highPA KA.isaExtensions + 8) 8
  | field {a : PAddr} {k : Nat} : KernelFields.Field a k → Cell a k

theorem Cell.bounds (c : Cell a k) :
    initRoPA.toNat ≤ a.toNat ∧ a.toNat + k ≤ Input.Tail.apPA.toNat := by
  cases c with
  | field h => exact h.bounds
  | _ => decide +kernel

theorem Cell.above (c : Cell a k) : initStackPA.toNat + initStackSize ≤ a.toNat :=
  Nat.le_trans (by decide +kernel) c.bounds.1

theorem Cell.counter (c : Cell a k) : apart preemptPA 4 a k := by
  cases c with
  | field h => cases h <;> decide +kernel
  | _ => decide +kernel

theorem move (h : ISA m word)
    (keep : ∀ {a k v}, Cell a k → Word m a k v → Word n a k v) : ISA n word :=
  ⟨⟨keep .armed h.armed,keep .mask h.mask⟩,h.kernel.move fun f old => keep (.field f) old⟩

theorem preserve (h : ISA m word)
    (keep : ∀ {a k v}, Word m a k v → initRoPA.toNat ≤ a.toNat →
      a.toNat + k ≤ Input.Tail.apPA.toNat → Word n a k v) : ISA n word :=
  h.move fun c old => keep old c.bounds.1 c.bounds.2

theorem high (h : ISA m word) (w : Writes m n a k)
    (above : Input.Tail.apPA.toNat ≤ a.toNat) : ISA n word :=
  h.preserve fun old _ hi => w.keep old (.inr (Nat.le_trans hi above))

end ISA
end M0.Runtime.Kspace.Table.DirectMap.PTE.Encode
