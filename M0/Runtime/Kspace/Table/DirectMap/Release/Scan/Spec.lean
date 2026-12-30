import M0.Runtime.Kspace.Table.DirectMap.Release.Code
import M0.Runtime.Kspace.Table.Enter.Spec

/-! The reverse DFS scan borrows one table. Only the entries in
[lo,n) must be valid leaves. The remaining bytes are unrestricted. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Scan
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris

structure Args (s : State) (a : PAddr) (n : Nat) (lo : Nat := 0) : Prop where
  count : s.regs.get 21 = Table.Enter.ord n
  lower : s.regs.get 22 = Table.Enter.ord lo
  bound : s.regs.get 23 = 513
  cursor : s.regs.get 24 = wordAt (direct a) (n-1)

/-- The two checks performed by the binary, V and any bit in RWX. -/
def Leaf (pte : PAddr) : Prop := pte &&& 1 = 1 ∧ pte &&& 14 ≠ 0

def Leaves (f : Bytes) (n : Nat) : Prop :=
  ∀ i, i < n → Leaf (Table.Enter.selected f i)

structure Post (s t : State) (lo : Nat := 0) : Prop where
  count : t.regs.get 21 = Table.Enter.ord lo
  keeps : ∀ k : BitVec 5, k ∉ [10,11,19,21,24,26] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (f : Bytes) (lo : Nat := 0) : Binary.Contract GF where
  entry := startPC
  exitPC := finishPC
  code := code body
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Post s t lo⌝ ∗ t.own cpu ∗ block a 4096 f

end M0.Runtime.Kspace.Table.DirectMap.Release.Scan
