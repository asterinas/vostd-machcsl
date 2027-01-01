import M0.Runtime.Kspace.Table.Cursor.New.Publish
import M0.Runtime.Kspace.Table.Cursor.Lock.Held
import M0.Runtime.Kspace.Table.Cursor.Lock.Prepare
import M0.Runtime.Kspace.Table.Cursor.Dfs.Clear.Spec

/-! A newly allocated subtree arrives at the common cursor tail
already locked. The caller supplies the frame and a subtree covering
its interval. No bound on the machine's RAM picks the guard level. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Locked
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Iris
open PadIntegral (Read)

variable {b : BootConfig} {s t u v z : State} {a source lo hi : PAddr} {d : Nat}
    {g : Pack.Guard} {q : RegMap}

def base (g : Pack.Guard) (lo : PAddr) := Lock.alignedMaskAt g.level &&& lo

def Covers (g : Pack.Guard) (lo hi : PAddr) : Prop :=
  g.level.setWidth 8 = 1 ∨ ∃ depth : Dfs.Start.Depth, depth.level = g.level.setWidth 8 ∧
    (Dfs.Start.Slice.mk depth (base g lo) lo hi).Valid

def setupRows := (code Lock.save ++ Lock.levelRows) ++ Lock.argsRows
def rows := (setupRows ++ Dfs.Clear.rows) ++ publishRows

structure Ready (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (source lo hi : PAddr)
    (g : Pack.Guard) : Prop where
  layout : Layout d
  depth : 368 ≤ d
  stack : s.regs.get 2 = sp d
  start : s.regs.get 19 = lo
  descriptor : s.regs.get 22 = Slot.va a 0
  locals : FrameArgs s.mem d source hi
  space : Walk.StackSpace s.mem
  held : Lock.HeldAt b s.mem a (g.level.setWidth 8)
  interval : Covers g lo hi

structure Sent (b : BootConfig) (s t : State) (a : PAddr) (d : Nat) (source lo hi : PAddr)
    (g : Pack.Guard) : Prop extends args : Lock.ArgsAt t a d source lo hi (base g lo) where
  level : t.regs.get 8 = g.level
  ending : t.regs.get 9 = hi
  origin : t.regs.get 19 = lo
  descriptor : t.regs.get 22 = Slot.va a 0
  gp : t.regs.get 3 = s.regs.get 3
  held : Lock.HeldAt b t.mem a (g.level.setWidth 8)
  writes : Writes s.mem t.mem (physical (sp d + 128)) 8
  locals : FrameArgs t.mem d source hi
  space : Walk.StackSpace t.mem

structure Post (b : BootConfig) (s z : State) (a : PAddr) (d : Nat) (source lo hi : PAddr)
    (g : Pack.Guard) (q : RegMap) : Prop where
  trace : ∃ t u v, Sent b s t a d source lo hi g ∧ Dfs.Clear.Post t u (d-240) ∧
    Pack.PostAt u v a d source hi g ∧ Return.PostAt v z q d source lo hi g.level

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (source lo hi : PAddr)
    (g : Pack.Guard) (q : RegMap) : Binary.Contract GF where
  entry := Lock.savePC
  exitPC := jumpPc (q.get 1)
  code := rows
  pre := iprop% s.own cpu ∗ block a 4096 (fun _ => 0)
  post := iprop% ∃ t : State, ⌜Post b s t a d source lo hi g q⌝ ∗ t.own cpu ∗ block a 4096 (fun _ => 0)

end M0.Runtime.Kspace.Table.Cursor.New.Locked
