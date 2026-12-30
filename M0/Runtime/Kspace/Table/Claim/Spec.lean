import M0.Runtime.Kspace.Table.Claim.Code
import M0.Runtime.FrameAllocator.Insertion.Stack
import M0.Runtime.FrameAllocator.Resolve.Spec
import M0.Runtime.Metadata.Borrow.Slot.Field

/-! Claim an unused descriptor for a page-table frame, initialize
its six payload bytes, and publish a shared reference. Any aligned
tracked frame, metadata value, result buffer and link register work. -/
namespace M0.Runtime.Kspace.Table.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u v : State} {a dst ra : PAddr} {b : BootConfig} {m n : Memory}

def flag (b : BootConfig) (a : PAddr) := Slot.pa b a 0 + 4
def metadata (s : State) := s.regs.get 12
def first (s : State) := Store.sw.value (metadata s)
def last (s : State) := Store.sh.value (metadata s >>> 32)

structure Ready (b : BootConfig) (s : State) (a dst : PAddr) : Prop where
  arg : s.regs.get 11 = a
  dest : s.regs.get 10 = dst
  shared : s.regs.get 13 = 0
  frame : Slot.Frame b a
  pub : Track.Published (Track.region b) s.mem
  free : Insertion.Released b s.mem a
  output : Resolve.Output dst s.mem
  low : (physical dst).toNat + 16 ≤ Input.Tail.apPA.toNat

structure Published (b : BootConfig) (m : Memory) (a : PAddr) (s : State) : Prop where
  data : Word m (Slot.pa b a 0) 4 (first s)
  flags : Word m (flag b a) 2 (last s)
  lock : Has m (flag b a) 4
  table : Word m (Slot.pa b a 6) 8 method
  count : Word m (Slot.pa b a 5) 8 1
  unlinked : Word m (Slot.pa b a 7) 8 0

structure Post (b : BootConfig) (s t : State) (a dst : PAddr) : Prop where
  regs : ∀ k : BitVec 5, k ∉ [11,12,14,15,16,17] → t.regs.get k = s.regs.get k
  result : Resolve.Found t.mem dst a
  published : Published b t.mem a s
  writes : ∃ m, Writes s.mem m (Slot.pa b a 0) 64 ∧ Writes m t.mem (physical dst) 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a dst : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a dst⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Claim
