import M0.Runtime.Kspace.Table.AllocEntry.Layout
import M0.Runtime.Kspace.Table.Enter.Store

/-! Publish an encoded PTE into a separately owned parent page. The
mutable entry and the guard holding its parent descriptor need not be
adjacent. Only the local copy and the descriptor counter are written
in the caller's memory. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Install
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)
open Report (Word)

def copyAt (d : Nat) := physical (top d+16)
def updated (f : Bytes) (i : Nat) (pte : PAddr) := Early.write f (8 * i) 8 pte

structure InputAt (b : BootConfig) (s : State) (root argPtr refPtr : PAddr) (i : Nat)
    (pte : PAddr) (n : BitVec 16) : Prop where
  entry : s.regs.get 8 = argPtr
  value : s.regs.get 10 = pte
  parent : s.regs.get 20 = refPtr
  delta : s.regs.get 23 = Clear.delta
  frame : Read imageBank s.mem refPtr 8 (Slot.va root 0)
  index : Read imageBank s.mem (argPtr+16) 8 (Enter.ord i)
  count : Word s.mem (Slot.pa b root 0) 2 n
  valid : Slot.Frame b root
  region : Memset.Region b.ram root 4096
  copyLegal : Early.legal (argPtr+8) 8 imageBank = true
  copySpace : Has s.mem (physical (argPtr+8)) 8
  separate : apart (physical (argPtr+8)) 8 (physical refPtr) 8
  bound : i < 512

/-- The original root constructor keeps its guard immediately before
the entry. Its stack bounds discharge the more general layout checks. -/
structure Input (b : BootConfig) (s : State) (root : PAddr) (d i : Nat)
    (pte : PAddr) (n : BitVec 16) : Prop where
  entry : s.regs.get 8 = top d+8
  value : s.regs.get 10 = pte
  parent : s.regs.get 20 = top d
  delta : s.regs.get 23 = Clear.delta
  frame : Read imageBank s.mem (top d) 8 (Slot.va root 0)
  index : Read imageBank s.mem (top d+24) 8 (Enter.ord i)
  count : Word s.mem (Slot.pa b root 0) 2 n
  valid : Slot.Frame b root
  region : Memset.Region b.ram root 4096
  room : Room d
  space : Walk.StackSpace s.mem
  bound : i < 512

theorem Input.atEntry {b : BootConfig} {s : State} {root pte : PAddr} {d i : Nat} {n : BitVec 16}
    (h : Input b s root d i pte n) : InputAt b s root (top d+8) (top d) i pte n := by
  refine ⟨h.entry,h.value,h.parent,h.delta,h.frame,?_,h.count,h.valid,h.region,?_,?_,?_,h.bound⟩
  · rw [BitVec.add_assoc]; exact h.index
  · rw [BitVec.add_assoc]; exact h.room.frame.pte.1
  · rw [BitVec.add_assoc]; exact h.space h.room.frame.pte.2
  apply Or.inr
  rw [BitVec.add_assoc, show (8 : PAddr) + 8 = 16 by rfl,h.room.frame.second]
  omega

structure Stored (b : BootConfig) (s t : State) (root copyPA refPtr pte : PAddr)
    (n : BitVec 16) : Prop where
  copy : Word t.mem copyPA 8 pte
  count : Word t.mem (Slot.pa b root 0) 2 (n+1)
  frame : Read imageBank t.mem refPtr 8 (Slot.va root 0)
  keep : ∀ k : BitVec 5, k ∉ [10,11,12] → t.regs.get k = s.regs.get k
  writes : ∃ m, Writes s.mem m copyPA 8 ∧ Writes m t.mem (Slot.pa b root 0) 2

abbrev PostAt (b : BootConfig) (s t : State) (root argPtr refPtr pte : PAddr) (n : BitVec 16) :=
  Stored b s t root (physical (argPtr+8)) refPtr pte n

abbrev Post (b : BootConfig) (s t : State) (root : PAddr) (d : Nat) (pte : PAddr) (n : BitVec 16) :=
  Stored b s t root (copyAt d) (top d) pte n

theorem advance {n : Nat} (hi : n < 512) :
    BitVec.ofNat 16 n + 1 = BitVec.ofNat 16 (n+1) ∧ (BitVec.ofNat 16 (n+1)).toNat = n+1 := by
  rw [BitVec.ofNat_add]
  refine ⟨rfl,?_⟩
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (root argPtr refPtr : PAddr) (i : Nat)
    (pte : PAddr) (n : BitVec 16) (f : Bytes) : Binary.Contract GF where
  entry := reprReturn
  exitPC := leavePC
  code := installRows
  pre := iprop(s.own cpu ∗ block root 4096 f)
  post := iprop% ∃ t : State, ⌜PostAt b s t root argPtr refPtr pte n⌝ ∗ t.own cpu ∗
    block root 4096 (updated f i pte)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (root : PAddr) (d i : Nat)
    (pte : PAddr) (n : BitVec 16) (f : Bytes) : Binary.Contract GF :=
  contractAt cpu b s root (top d+8) (top d) i pte n f

end M0.Runtime.Kspace.Table.AllocEntry.Install
