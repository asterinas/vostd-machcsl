import M0.Runtime.Allocation.Space
import M0.Runtime.Allocation.Issue
import MachCSL.Binary.Function

/-! A fragmented low arena may have enough room for the pointer table
but too little space for all the AP copies. The first high page follows
from the low limit. The supplied high cursor can already be in use.
Keep the stronger single-cursor contract for the contiguous boot path. -/

namespace M0.Runtime.Allocation.Spill
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

/-- The caller's bank and the allocator's selected ranges are distinct
inputs. A boot plan bounds the original low layout of the table. -/
structure Layout (b : BootConfig) where
  arena : Pools.Arena
  upper : PAddr

variable {b : BootConfig}

namespace Layout
variable (l : Layout b)

/-- Number of complete pages left in the low arena after the table. -/
def cut := (l.arena.lowLimit.toNat - copiesStart b) / 4096

def lo (j : Nat) := dst b (min j l.cut)
def upperNat (j : Nat) := l.upper.toNat + 4096 * (j - l.cut)
def hi (j : Nat) := BitVec.ofNat 64 (l.upperNat j)
def target (j : Nat) := if j < l.cut then dst b j else l.hi j

/-- The table is low and at least one data page must be high. Bounds
are checked as natural numbers before encoding the new cursors. A
shorter prefix can be used to reach the first rejected request. -/
structure Valid (stop : Nat := b.harts-1) : Prop where
  plan : Plan b true
  bank : l.arena.ram = b.ram
  base : l.arena.lowBase.toNat ≤ (table b).toNat
  fits : copiesStart b ≤ l.arena.lowLimit.toNat
  short : l.arena.lowLimit.toNat < metaStart b
  split : 2^32 ≤ l.arena.highBase.toNat
  start : l.arena.highBase.toNat ≤ l.upper.toNat
  aligned : l.upper.toNat % 4096 = 0
  capacity : l.upperNat stop ≤ l.arena.highLimit.toNat
  accessible : l.arena.highLimit.toNat ≤ b.ram.limit
  mapped : l.upperNat stop ≤ linearLimit
  bounded : stop ≤ b.harts-1

end Layout

/-- The heap can be split into separate spans. No free memory is
assumed in the gap between the two pools. -/
structure Backed (l : Layout b) (m : Memory) (stop : Nat := b.harts-1) : Prop where
  src : Readable m sourcePA
  table : TableSpace b m
  dest : ∀ j < stop, Readable m (l.target j)
  whole : ∀ j < stop, Whole (l.target j + cpuOff) 8 m

structure Before (l : Layout b) (m : Memory) (stop : Nat := b.harts-1) : Prop where
  stack : Stack m
  fields : Fields l.arena m (table b) 0 l.upper
  empty : Empty m
  id : Has m current 4
  count : Has m num 4
  template : Template m
  backed : Backed l m stop

/-- The template overlaps live allocator state. Remember the memory
read by each memcpy immediately after that allocation. -/
structure Published (l : Layout b) (initial result : Memory) (j : Nat) : Prop where
  cell : Word result (slot b j) 8 (l.target j)
  data : Data result (l.target j)
  snapshot : ∃ src, Changes initial src 16 ∧ Fields l.arena src (l.lo (j+1)) 0 (l.hi (j+1)) ∧
    ∀ k < 512, ∃ v : PAddr, Word src (wordAt sourcePA k) 8 v ∧
      Word result (wordAt (l.target j) k) 8 v

structure AtMeta (l : Layout b) (m : Memory) (s : State) : Prop where
  link : s.regs.get 1 = KA.ostdInit + 0xf6
  stack : s.regs.get 2 = KernelInit.linked.second
  gp : bootGP s.regs
  id : Word s.mem current 4 0
  count : Word s.mem num 4 (harts b)
  fields : Fields l.arena s.mem (l.lo (b.harts-1)) 0 (l.hi (b.harts-1))
  base : Word s.mem storages 8 (direct (table b))
  length : Word s.mem (storages+8) 8 (apCount b)
  flag : Word s.mem Allocation.flag 4 2
  shape : s.mem.map View.area = m.map View.area
  keep : ∀ {a n v}, Word m a n v → Stable a n → apart (alloc+0x38) 8 a n → Word s.mem a n v
  copies : ∃ start, Writes m start framePA 80 ∧ ∀ j < b.harts-1, Published l start s.mem j

open Iris Iris.BI

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (l : Layout b) (s : State) : Binary.Contract GF where
  entry := invoke
  exitPC := KA.frameMeta
  code := program.rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜AtMeta l s.mem t⌝ ∗ t.own cpu

end M0.Runtime.Allocation.Spill
