import M0.Runtime.Kspace.Pool.Balance.Code
import M0.Runtime.Metadata.Borrow.Segment.Contract
import M0.Runtime.FrameAllocator.Buddy.Order
import M0.Code.InitImage

/-! OSDK balances the pools after both successful and failed allocations.
The two byte counts need not be page multiples. Small imbalances can
pass an all-ones 32-bit order to the transfer function. -/
namespace M0.Runtime.Kspace.Pool.Balance
open MachCSL M0.Early Allocation Iris
open PadIntegral (Read)

structure Inputs where
  pool : PAddr
  cell : PAddr
  lock : PAddr
  flag : BitVec 8
  cpus : BitVec 32
  total : PAddr
  held : PAddr

namespace Inputs
variable (p : Inputs)

def share := p.total / p.cpus.setWidth 64
def half := p.share >>> 1
def upper := p.share &&& (-2)
def lower := p.share >>> 4

def move : Option Bool :=
  if p.upper ≤ p.held then
    if p.held = 0 then none else some false
  else if p.lower ≤ p.held then none else some true

def delta (inward : Bool) := if inward then p.half - p.held else p.held - p.half
def pages (inward : Bool) := p.delta inward >>> 12
def order (inward : Bool) : PAddr :=
  if p.pages inward = 0 then 0xffffffff else BitVec.ofNat 64 (p.pages inward).toNat.log2

def source (inward : Bool) := if inward then p.lock + 8 else p.pool
def dest (inward : Bool) := if inward then p.pool else p.lock + 8

def exitPC (s : State) := match p.move with
  | none => jumpPc (s.regs.get 1)
  | some inward => transferPC inward

end Inputs

structure Ready (s : State) (p : Inputs) : Prop where
  pool : s.regs.get 10 = p.pool
  slot : s.regs.get 11 = p.cell
  tag : Read imageBank s.mem (p.cell+8) 1 p.flag
  heldLock : p.flag.setWidth 64 ≠ 2
  guard : Read imageBank s.mem p.cell 8 p.lock
  amount : Read imageBank s.mem (p.lock + 0x408) 8 p.total
  count : Read imageBank s.mem KA.numCpus 4 p.cpus
  positive : p.cpus.setWidth 64 ≠ 0
  available : Read imageBank s.mem (p.pool + 0x240) 8 p.held

structure Post (s t : State) (p : Inputs) : Prop where
  mem : t.mem = s.mem
  keeps : ∀ k : BitVec 5, k ∉ [5,6,10,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k
  args : ∀ inward, p.move = some inward → t.regs.get 10 = p.source inward ∧
    t.regs.get 11 = p.dest inward ∧ t.regs.get 12 = p.order inward

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (p : Inputs) : Binary.Contract GF where
  entry := entry
  exitPC := p.exitPC s
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t p⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Pool.Balance
