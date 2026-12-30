import M0.Runtime.Kspace.Table.DirectMap.Resume.Code
import M0.Runtime.Metadata.Borrow.Segment.Contract
import M0.Runtime.PadIntegral.Spec

/-! A descent replaces one inactive guard in a live cursor. Its stale
payload need not be zero. The two tail levels share this contract. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Resume
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (Read)
set_option maxRecDepth 65536
set_option maxHeartbeats 2300000
open Iris

inductive Step where
  | third
  | second

def Step.byte : Step → BitVec 8
  | .third => 3
  | .second => 2

def Step.next (step : Step) : PAddr := step.byte.zeroExtend 64 - 1
def Step.offset (step : Step) : PAddr := (step.next - 1) <<< 4
def exitPC (step : Step) (request : PAddr) :=
  if request = step.next then Check.entry else Down.comparePC

structure Ready (s : State) (base child request : PAddr) (step : Step) : Prop where
  frame : s.regs.get 8 = base
  ok : s.regs.get 10 = 1
  ptr : s.regs.get 11 = child
  want : s.regs.get 21 = request
  bound : s.regs.get 23 = 3
  active : s.regs.get 24 = 1
  level : Read imageBank s.mem (base + 104) 1 step.byte
  empty : Read imageBank s.mem (base + step.offset) 8 0
  stale : ∃ w, Read imageBank s.mem (base + step.offset + 8) 8 w

structure Layout (base : PAddr) (step : Step) : Prop where
  adjacent : (physical (base + step.offset + 8)).toNat =
    (physical (base + step.offset)).toNat + 8
  below : (physical (base + step.offset)).toNat + 16 ≤ (physical (base + 104)).toNat

structure Post (s t : State) (base child : PAddr) (step : Step) : Prop where
  current : t.regs.get 11 = step.next
  level : Read imageBank t.mem (base + 104) 1 (step.next.truncate 8)
  active : Read imageBank t.mem (base + step.offset) 8 1
  ptr : Read imageBank t.mem (base + step.offset + 8) 8 child
  writes : ∃ m, Writes s.mem m (physical (base + 104)) 1 ∧
    Writes m t.mem (physical (base + step.offset)) 16
  keeps : ∀ k : BitVec 5, k ∉ [10,11,12,13] → t.regs.get k = s.regs.get k

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (base child request : PAddr) (step : Step) :
    Binary.Contract GF where
  entry := entry
  exitPC := exitPC step request
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t base child step⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Resume
