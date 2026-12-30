import M0.Runtime.Kspace.Table.DirectMap.Drop.Code
import M0.Runtime.Kspace.Table.DirectMap.Preserve
import M0.Runtime.Kspace.Table.Cursor.Lock.Prepare
import M0.Runtime.Kspace.Table.Cursor.New.Return.Client

/-! A constructed cursor owns one active guard. Drop clears its tag
and moves the descriptor and the original lock range into the release
arguments. The descriptor lock itself is still held at this boundary. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.New
open PadIntegral (Read)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u : State} {a limit ra : PAddr} {d i : Nat} {m n : Memory}

def base (d : Nat) := Stack.addr d + 48
def tag (d i : Nat) := base d + BitVec.ofNat 64 (16 * i)
def saved (d : Nat) := Stack.addr d + (-8)

structure Ready (s : State) (d : Nat) (a limit : PAddr) : Prop where
  room : Cursor.Room d
  depth : 16 ≤ d
  space : Walk.StackSpace s.mem
  stack : s.regs.get 2 = Stack.addr d
  object : ∃ va, Cursor.New.Return.Object s.mem a limit d (base d) va

structure Args (t : State) (d : Nat) (a limit ra : PAddr) : Prop where
  stack : t.regs.get 2 = Stack.addr d
  link : t.regs.get 1 = ra
  descriptor : t.regs.get 10 = Slot.va a 0
  subtree : t.regs.get 11 = Cursor.Lock.subtreeBase limit
  beginAt : t.regs.get 12 = direct 0
  stop : t.regs.get 13 = direct limit
  empty : ∀ i < 4, Read imageBank t.mem (tag d i) 8 0
  space : Walk.StackSpace t.mem

structure Post (s t : State) (d : Nat) (a limit : PAddr) (ra : PAddr := returnPC) : Prop
    extends Args t d a limit ra where
  keeps : ∀ k : BitVec 5, k ∉ [1,2,6,10,11,12,13,14,15] → t.regs.get k = s.regs.get k
  writes : Writes s.mem t.mem initStackPA initStackSize
  edits : ∃ m, Writes s.mem m (physical (saved d)) 8 ∧
    Writes m t.mem (physical (tag d (Pack.selected limit))) 8

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (a limit : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t d a limit⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Drop
