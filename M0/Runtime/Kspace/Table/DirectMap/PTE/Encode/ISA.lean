import M0.Runtime.Metadata.Borrow.Captured.Extensions
import M0.Runtime.Format.KernelFields.Static
import M0.Runtime.Kspace.Record.Upper

/-! The encoder itself reads only the extension bits. The table
constructor also carries the live inputs of the later kernel mapping,
including the physical load offset, across its allocations. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Encode
open MachCSL M0.Early Metadata Metadata.Borrow Allocation
open Report (Word)

structure ExtensionBits (m : Memory) (word : PAddr) : Prop where
  armed : Word m (KA.highPA KA.isaExtensions + 16) 4 2
  mask : Word m (KA.highPA KA.isaExtensions + 8) 8 word

theorem ExtensionBits.ofExtensions (h : Captured.Extensions m) :
    ∃ word, ExtensionBits m word := by
  obtain ⟨x,w⟩ := h.mask
  exact ⟨x,h.ready,w⟩

structure Initial (m : Memory) (word : PAddr) : Prop extends ExtensionBits m word where
  kernel : KernelFields m

structure ISA (m : Memory) (word : PAddr) (harts : Nat) : Prop extends Initial m word where
  cpus : Word m (KA.highPA KA.numCpus) 4 (BitVec.ofNat 32 harts)
  caller : Record.Upper m

namespace ISA

variable {harts : Nat} {m n : Memory} {word a : PAddr} {k : Nat}

inductive Cell : PAddr → Nat → Prop where
  | cpus : Cell (KA.highPA KA.numCpus) 4
  | armed : Cell (KA.highPA KA.isaExtensions + 16) 4
  | ra : Cell (Caller.addr (1,344)) 8
  | fp : Cell (Caller.addr (8,336)) 8
  | s1 : Cell (Caller.addr (9,328)) 8
  | s2 : Cell (Caller.addr (18,320)) 8
  | s3 : Cell (Caller.addr (19,312)) 8
  | mask : Cell (KA.highPA KA.isaExtensions + 8) 8
  | field {a : PAddr} {k : Nat} : KernelFields.Field a k → Cell a k

theorem Cell.bounds (c : Cell a k) :
    initStackPA.toNat + initStackSize ≤ a.toNat ∧ a.toNat + k ≤ Input.Tail.apPA.toNat := by
  cases c with
  | field h => exact ⟨Nat.le_trans (by decide +kernel) h.bounds.1,h.bounds.2⟩
  | _ => decide +kernel

theorem Cell.above (c : Cell a k) : initStackPA.toNat + initStackSize ≤ a.toNat :=
  c.bounds.1

theorem Cell.counter (c : Cell a k) : apart preemptPA 4 a k := by
  cases c with
  | field h => cases h <;> decide +kernel
  | _ => decide +kernel

theorem move (h : ISA m word harts)
    (keep : ∀ {a k v}, Cell a k → Word m a k v → Word n a k v) : ISA n word harts :=
  ⟨⟨⟨keep .armed h.armed,keep .mask h.mask⟩,h.kernel.move fun f old => keep (.field f) old⟩,
    keep .cpus h.cpus,keep .ra h.caller.ra,h.caller.fp.imp fun _ => keep .fp,
    h.caller.s1.imp fun _ => keep .s1,h.caller.s2.imp fun _ => keep .s2,
    h.caller.s3.imp fun _ => keep .s3⟩

theorem preserve (h : ISA m word harts)
    (keep : ∀ {a k v}, Word m a k v → initStackPA.toNat + initStackSize ≤ a.toNat →
      a.toNat + k ≤ Input.Tail.apPA.toNat → Word n a k v) : ISA n word harts :=
  h.move fun c old => keep old c.bounds.1 c.bounds.2

theorem high (h : ISA m word harts) (w : Writes m n a k)
    (above : Input.Tail.apPA.toNat ≤ a.toNat) : ISA n word harts :=
  h.preserve fun old _ hi => w.keep old (.inr (Nat.le_trans hi above))

end ISA
end M0.Runtime.Kspace.Table.DirectMap.PTE.Encode
