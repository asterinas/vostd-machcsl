import M0.Runtime.Kspace.Table.Cursor.Dfs.Read.Code
import M0.Runtime.Kspace.Table.Enter.Lookup

/-! Read one PTE of any directly mapped node. The machine returns
the exact loaded bits, preserving all callee-saved registers and
the full input page, on both the skip and descent edges. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure Ready (bank : RamBank) (s : State) (a : PAddr) (i : Nat) : Prop where
  region : Memset.Region bank a 4096
  bound : i < 512
  ptr : s.regs.get 23 = wordAt (direct a) i
  left : s.regs.get 25 = BitVec.ofNat 64 (512 - i)

def exitPC (pte : PAddr) :=
  if pte &&& 1 = 0 then skipPC else if pte &&& 14 = 0 then validPC else skipPC

structure Post (s t : State) (value : PAddr) : Prop where
  pte : t.regs.get 10 = value
  keeps : ∀ k : BitVec 5, k ∉ [10,11] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (i : Nat) (f : Bytes) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC (Enter.selected f i)
  code := rows
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Post s t (Enter.selected f i)⌝ ∗ t.own cpu ∗ block a 4096 f

end M0.Runtime.Kspace.Table.Cursor.Dfs.Read
