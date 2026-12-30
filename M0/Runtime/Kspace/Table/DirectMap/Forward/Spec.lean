import M0.Runtime.Kspace.Table.DirectMap.Forward.Code
import M0.Runtime.Kspace.Table.DirectMap.Enter.Bounds

/-! The cursor and guard agree on the current level. No intermediate
guard is dropped on this path, even when crossing an index boundary. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Forward
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s t : State} {base sp start : PAddr} {l : Depth}

def advance (start : PAddr) (l : Depth) : PAddr :=
  l.word + (start &&& (0 - l.word))

structure Ready (s : State) (base sp start : PAddr) (l : Depth) : Prop where
  stack : s.regs.get 2 = sp
  cursor : s.regs.get 10 = base
  ok : legal (sp + (-8)) 8 imageBank = true
  free : Has s.mem (physical (sp + (-8))) 8
  level : Read imageBank s.mem (base + 104) 1 l.level
  current : Read imageBank s.mem (base + 105) 1 l.level
  value : Read imageBank s.mem (base + 80) 8 start
  below : (physical (sp + (-8))).toNat + 8 ≤ (physical (base + 80)).toNat
  low : (physical (base + 80)).toNat ≤ (physical (base + 104)).toNat
  high : (physical (base + 80)).toNat ≤ (physical (base + 105)).toNat

structure Post (s t : State) (base sp start : PAddr) (l : Depth) : Prop where
  stack : t.regs.get 2 = sp
  ra : t.regs.get 1 = s.regs.get 1
  value : Read imageBank t.mem (base + 80) 8 (advance start l)
  keeps : ∀ k : BitVec 5, k ∉ [1,2,11,12,13,14,15,16] → t.regs.get k = s.regs.get k
  edits : ∃ m, Writes s.mem m (physical (sp + (-8))) 8 ∧ Writes m t.mem (physical (base+80)) 8

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base sp start : PAddr) (l : Depth) : Binary.Contract GF where
  entry := entry
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t base sp start l⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Forward
