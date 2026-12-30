import M0.Runtime.Kspace.Table.DirectMap.Release.Code
import M0.Runtime.Kspace.Table.DirectMap.Drop.Spec
import M0.Runtime.Kspace.Table.Cursor.Lock.Held
import M0.Runtime.Kspace.Table.Cursor.Dfs.Open

/-! Nonleaf DFS release starts with the lock descriptor in a0. The
bounds are those of the original lock request. The scan proceeds
backwards, so x21 is the exclusive end and x24 points one slot below it. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice)
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t : State} {a : PAddr} {d : Nat} {r : Slice}

def bytes : BitVec 12 := 112
def sp (d : Nat) := Stack.addr (d-112)

structure Room (d : Nat) : Prop where
  aligned : d % 8 = 0
  lower : 112 ≤ d
  upper : d ≤ initStackSize

structure Ready (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (r : Slice) : Prop where
  room : Room d
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  frame : Slot.Frame b a
  level : Word s.mem (Slot.pa b a 0 + 3) 1 r.depth.level
  node : s.regs.get 10 = Slot.va a 0
  base : s.regs.get 11 = r.base
  low : s.regs.get 12 = r.low
  high : s.regs.get 13 = r.high
  valid : r.Valid

theorem fromDrop {limit ra : PAddr} (args : Drop.Args s d a limit ra)
    (held : Cursor.Lock.Held b s.mem a limit) (room : Cursor.Room d)
    (depth : 112 ≤ d) (base : Cursor.Range limit) :
    Ready b s a d (Cursor.Dfs.slice limit) := by
  have := room.upper
  exact ⟨⟨room.aligned,depth,by omega⟩,args.stack,args.space,held.frame,
    by rw [Cursor.Dfs.sliceLevel]; exact held.level,args.descriptor,args.subtree,args.beginAt,
    args.stop,Cursor.Dfs.sliceValid base⟩

structure Post (b : BootConfig) (s t : State) (a : PAddr) (d : Nat) (r : Slice) : Prop where
  stack : t.regs.get 2 = sp d
  gp : t.regs.get 3 = s.regs.get 3
  tp : t.regs.get 4 = s.regs.get 4
  saved : Callee.Frame.Saved bytes (sp d) s.regs t.mem
  node : t.regs.get 8 = Slot.va a 0
  high : t.regs.get 9 = r.high
  low : t.regs.get 18 = r.low
  current : t.regs.get 19 = r.depth.word * BitVec.ofNat 64 (r.stop-1) + r.base
  stride : t.regs.get 20 = r.depth.word
  stop : t.regs.get 21 = BitVec.ofNat 64 r.stop
  first : t.regs.get 22 = BitVec.ofNat 64 r.first
  bound : t.regs.get 23 = 513
  ptr : t.regs.get 24 = wordAt (direct a) (r.stop-1)
  bias : t.regs.get 25 = Setup.metaBase
  following : t.regs.get 26 = r.depth.word * BitVec.ofNat 64 r.stop + r.base
  mask : t.regs.get 27 = Cursor.Dfs.Start.ppnMask
  level : Word t.mem (Slot.pa b a 0 + 3) 1 r.depth.level
  space : Walk.StackSpace t.mem
  writes : Writes s.mem t.mem (physical (sp d)) 112

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (r : Slice) :
    Binary.Contract GF where
  entry := entryPC
  exitPC := startPC
  code := head
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b s t a d r⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Release.Enter
