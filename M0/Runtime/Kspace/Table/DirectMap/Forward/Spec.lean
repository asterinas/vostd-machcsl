import M0.Runtime.Kspace.Table.DirectMap.Forward.Code
import M0.Runtime.Kspace.Table.DirectMap.Enter.Bounds

/-! The cursor may have descended below its original lock level. Both the
equal-level and nonzero-index cases leave all guards in place. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s t : State} {base sp start : PAddr} {l : Depth}

def advanceAt (start : PAddr) (l : Page) : PAddr :=
  l.word + (start &&& (0 - l.word))

def advance (start : PAddr) (l : Depth) : PAddr :=
  l.word + (start &&& (0 - l.word))

structure ReadyAt (s : State) (base sp start : PAddr) (l : Page) (g : Page) : Prop where
  stack : s.regs.get 2 = sp
  cursor : s.regs.get 10 = base
  ok : legal (sp + (-8)) 8 imageBank = true
  free : Has s.mem (physical (sp + (-8))) 8
  level : Read imageBank s.mem (base + 104) 1 l.level
  current : Read imageBank s.mem (base + 105) 1 g.level
  value : Read imageBank s.mem (base + 80) 8 start
  below : (physical (sp + (-8))).toNat + 8 ≤ (physical (base + 80)).toNat
  low : (physical (base + 80)).toNat ≤ (physical (base + 104)).toNat
  high : (physical (base + 80)).toNat ≤ (physical (base + 105)).toNat

abbrev Ready (s : State) (base sp start : PAddr) (l : Depth) :=
  ReadyAt s base sp start (.large l) (.large l)

structure PostAt (s t : State) (base sp start : PAddr) (l : Page) : Prop where
  stack : t.regs.get 2 = sp
  ra : t.regs.get 1 = s.regs.get 1
  value : Read imageBank t.mem (base + 80) 8 (advanceAt start l)
  keeps : ∀ k : BitVec 5, k ∉ [1,2,11,12,13,14,15,16] → t.regs.get k = s.regs.get k
  edits : ∃ m, Writes s.mem m (physical (sp + (-8))) 8 ∧ Writes m t.mem (physical (base+80)) 8

abbrev Post (s t : State) (base sp start : PAddr) (l : Depth) :=
  PostAt s t base sp start (.large l)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base sp start : PAddr) (l : Depth) : Binary.Contract GF where
  entry := entry
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t base sp start l⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Forward
