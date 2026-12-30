import M0.Runtime.Kspace.Table.DirectMap.Check.Code
import M0.Runtime.Kspace.Table.DirectMap.Spec
import M0.Runtime.Kspace.Table.Cursor.Dfs.Root.Spec
import M0.Runtime.Kspace.Table.Cursor.New.Return.Client

/-! The guard selected by the cursor level names a live page. The
fourth level reads slot 256 in the root. At the third level, the
same code visits slot zero in a newly cleared child. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Check
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Cursor (wide)
open Replenish.Cycle (Output)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {s t u : State} {b : BootConfig} {a root child limit : PAddr}
    {out : Output} {d : Nat}

def idx (limit : PAddr) : Nat := if wide limit then 256 else 0
def exitPC (limit : PAddr) := if wide limit then presentPC else vacantPC
def amount (limit : PAddr) := (first limit).factor + 3

def Lookup (b : BootConfig) (a child : PAddr) (out : Output) (limit : PAddr) : Prop :=
  if wide limit then Memset.Region b.ram a 4096 ∧ Enter.selected out.page 256 &&& 1 = 1
  else Memset.Region b.ram child 4096 ∧ child ∈ out.cache.used

structure Ready (s : State) (limit : PAddr) (d : Nat) : Prop where
  cursor : s.regs.get 8 = Stack.addr d + 48
  level : s.regs.get 21 = Cursor.level limit
  factor : s.regs.get 20 = (first limit).factor
  bias : s.regs.get 22 = Clear.delta

structure Post (s t : State) (limit : PAddr) : Prop where
  tag : t.regs.get 10 = if wide limit then 1 else 0
  offset : t.regs.get 11 = Enter.offset (idx limit)
  shift : t.regs.get 20 = amount limit
  order : t.regs.get 21 = Cursor.level limit + (-1)
  keeps : ∀ k : BitVec 5, k ∉ [10,11,20,21] → t.regs.get k = s.regs.get k
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (real : BootImage) (a limit : PAddr) (out : Output) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC limit
  code := rows
  pre := iprop(s.own cpu ∗ Cursor.Dfs.Root.owned real a out)
  post := iprop% ∃ t : State, ⌜Post s t limit⌝ ∗ t.own cpu ∗ Cursor.Dfs.Root.owned real a out

end M0.Runtime.Kspace.Table.DirectMap.Check
