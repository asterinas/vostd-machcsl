import M0.Runtime.Kspace.Table.DirectMap.Branch.Code
import M0.Runtime.Kspace.Table.DirectMap.Check.Spec

/-! Model the terminal calls separately. The choice follows the
PTE just loaded from the live page, including a valid nonleaf entry. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1700000

variable {s t : State} {limit sp cursor item : PAddr}

def target (limit : PAddr) := if Cursor.wide limit then KA.mapPanic else KA.replaceEntry

structure Ready (s : State) (sp cursor item : PAddr) : Prop where
  stack : s.regs.get 2 = sp
  table : s.regs.get 8 = cursor
  value : s.regs.get 9 = item

structure Post (s t : State) (limit sp cursor item : PAddr) : Prop where
  mem : t.mem = s.mem
  stack : t.regs.get 2 = sp
  savedCursor : t.regs.get 8 = cursor
  ra : t.regs.get 1 = if Cursor.wide limit then panicReturn else replaceReturn
  first : t.regs.get 10 = if Cursor.wide limit then diagnostic else sp + 24
  second : t.regs.get 11 = if Cursor.wide limit then 0x47 else cursor
  third : t.regs.get 12 = if Cursor.wide limit then location else item

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (limit sp cursor item : PAddr) : Binary.Contract GF where
  entry := Check.exitPC limit
  exitPC := target limit
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t limit sp cursor item⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Branch
