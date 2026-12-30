import M0.Runtime.Kspace.Table.AllocEntry.Layout
import M0.Runtime.Kspace.Table.Enter.Store

/-! Publish the encoded PTE into a root that is still ordinary owned
memory. The caller receives the updated page, an updated entry copy
on its own stack, and a single increment of the root's child count. -/
namespace M0.Runtime.Kspace.Table.AllocEntry.Install
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris
open PadIntegral (Read)
open Report (Word)

def copyAt (d : Nat) := physical (top d+16)
def updated (f : Bytes) (i : Nat) (pte : PAddr) := Early.write f (8 * i) 8 pte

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

structure Post (b : BootConfig) (s t : State) (root : PAddr) (d : Nat)
    (pte : PAddr) (n : BitVec 16) : Prop where
  copy : Word t.mem (copyAt d) 8 pte
  count : Word t.mem (Slot.pa b root 0) 2 (n+1)
  frame : Read imageBank t.mem (top d) 8 (Slot.va root 0)
  keep : ∀ k : BitVec 5, k ∉ [10,11,12] → t.regs.get k = s.regs.get k
  writes : ∃ m, Writes s.mem m (copyAt d) 8 ∧ Writes m t.mem (Slot.pa b root 0) 2

theorem advance {n : Nat} (hi : n < 512) :
    BitVec.ofNat 16 n + 1 = BitVec.ofNat 16 (n+1) ∧ (BitVec.ofNat 16 (n+1)).toNat = n+1 := by
  rw [BitVec.ofNat_add]
  refine ⟨rfl,?_⟩
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (root : PAddr) (d i : Nat)
    (pte : PAddr) (n : BitVec 16) (f : Bytes) : Binary.Contract GF where
  entry := reprReturn
  exitPC := leavePC
  code := installRows
  pre := iprop(s.own cpu ∗ block root 4096 f)
  post := iprop% ∃ t : State, ⌜Post b s t root d pte n⌝ ∗ t.own cpu ∗
    block root 4096 (updated f i pte)

end M0.Runtime.Kspace.Table.AllocEntry.Install
