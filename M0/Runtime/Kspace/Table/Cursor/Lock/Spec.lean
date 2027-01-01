import M0.Runtime.Kspace.Table.Cursor.Lock.Code
import M0.Runtime.Kspace.Table.Cursor.Node
import M0.Runtime.Kspace.Table.Cursor.New.Spec
import M0.Runtime.Kspace.Table.Lock.Spec

/-! The range lock may start at the root or at its first child.
Both cases use a live descriptor and a free lock byte. All the
remaining bytes of the lock word are preserved by the exchange. -/
namespace M0.Runtime.Kspace.Table.Cursor.Lock
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open PadIntegral (Read)

open Iris

def field (b : BootConfig) (a : PAddr) := Slot.pa b a 0 + 4
/-- A level-four lock spans 2^48 bytes, so its base precedes the
upper canonical direct-map start by half the root's range. -/
def subtreeBase (limit : PAddr) : PAddr := if wide limit then 0xffff000000000000 else direct 0
def byteLevel (limit : PAddr) : BitVec 8 := (Cursor.level limit).setWidth 8

structure Cell (b : BootConfig) (m : Memory) (a limit : PAddr) (x : BitVec 32) : Prop where
  frame : Slot.Frame b a
  lock : Word m (field b a) 4 x
  clear : x &&& 255 = 0
  alive : Word m (Slot.pa b a 0 + 2) 1 0
  level : Word m (Slot.pa b a 0 + 3) 1 (byteLevel limit)

theorem Cell.ofNode {b : BootConfig} {m : Memory} {a limit : PAddr}
    (node : Node b m a (byteLevel limit)) : ∃ x, Cell b m a limit x := by
  obtain ⟨x,lock,clear⟩ := node.unlocked
  exact ⟨x,node.frame,lock,clear,node.stray,node.level⟩

/-- Arguments shared by both cursor creations. The frame holds the
call site and the exclusive end of the virtual interval. -/
structure ReadyAt (b : BootConfig) (s : State) (a limit : PAddr) (x : BitVec 32) (d : Nat)
    (source lo hi : PAddr) :
    Prop extends Cell b s.mem a limit x where
  stack : s.regs.get 2 = New.sp d
  selected : s.regs.get 9 = a
  start : s.regs.get 19 = lo
  bias : s.regs.get 25 = Setup.metaBase
  room : Cursor.Room d
  depth : 240 ≤ d
  space : Walk.StackSpace s.mem
  locals : New.FrameArgs s.mem d source hi

abbrev Ready (b : BootConfig) (s : State) (a limit : PAddr) (x : BitVec 32) (d : Nat) :=
  ReadyAt b s a limit x d Cursor.location (direct 0) (direct limit)

structure ArgsAt (s : State) (a : PAddr) (d : Nat) (source lo hi baseVA : PAddr) : Prop where
  stack : s.regs.get 2 = New.sp d
  token : s.regs.get 10 = Stack.addr d + 327
  location : s.regs.get 11 = source
  ptr : s.regs.get 12 = New.sp d + 128
  beginAt : s.regs.get 13 = baseVA
  start : s.regs.get 14 = lo
  stop : s.regs.get 15 = hi
  ra : s.regs.get 1 = returnPC
  saved : Read imageBank s.mem (New.sp d + 128) 8 (Slot.va a 0)

abbrev Args (s : State) (a limit : PAddr) (d : Nat) :=
  ArgsAt s a d Cursor.location (direct 0) (direct limit) (subtreeBase limit)

structure PostAt (b : BootConfig) (s t : State) (a limit : PAddr) (x : BitVec 32) (d : Nat)
    (source lo hi baseVA : PAddr) : Prop extends ArgsAt t a d source lo hi baseVA where
  level : t.regs.get 8 = Cursor.level limit
  ending : t.regs.get 9 = hi
  origin : t.regs.get 19 = lo
  descriptor : t.regs.get 22 = Slot.va a 0
  gp : t.regs.get 3 = s.regs.get 3
  lock : Word t.mem (field b a) 4 (x ^^^ 1)
  edits : ∃ m, Writes s.mem m (field b a) 4 ∧
    Writes m t.mem (physical (New.sp d + 128)) 8
  locals : New.FrameArgs t.mem d source hi
  space : Walk.StackSpace t.mem

abbrev Post (b : BootConfig) (s t : State) (a limit : PAddr) (x : BitVec 32) (d : Nat) :=
  PostAt b s t a limit x d Cursor.location (direct 0) (direct limit) (subtreeBase limit)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a limit : PAddr) (x : BitVec 32) (d : Nat) :
    Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a limit x d⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Cursor.Lock
