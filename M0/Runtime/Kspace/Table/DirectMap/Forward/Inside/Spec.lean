import M0.Runtime.Kspace.Table.DirectMap.Forward.Spec
import M0.Runtime.Kspace.Table.DirectMap.Check.Spec

/-! A cursor below the original guard level can stay on the same table
if moving forward leaves a nonzero slot index at the current level. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward.Inside
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s t : State} {base sp start : PAddr} {l : Page} {g : Depth}

def index (l : Page) (start : PAddr) :=
  Check.shiftedLevel l (advanceAt start l) &&& 511

structure Ready (s : State) (base sp start : PAddr) (l : Page) (g : Depth) : Prop
    extends ReadyAt s base sp start l g where
  lower : bcond .BGEU l.tag g.tag = false
  inside : index l start ≠ 0

structure Post (s t : State) (base sp start : PAddr) (l : Page) : Prop where
  stack : t.regs.get 2 = sp
  ra : t.regs.get 1 = s.regs.get 1
  value : Read imageBank t.mem (base + 80) 8 (advanceAt start l)
  keeps : ∀ k : BitVec 5, k ∉ [1,2,5,11,12,13,14,15,16,17] → t.regs.get k = s.regs.get k
  edits : ∃ m, Writes s.mem m (physical (sp + (-8))) 8 ∧ Writes m t.mem (physical (base+80)) 8

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base sp start : PAddr) (l : Page) : Binary.Contract GF where
  entry := entry
  exitPC := jumpPc (s.regs.get 1)
  code := insideRows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t base sp start l⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Forward.Inside
