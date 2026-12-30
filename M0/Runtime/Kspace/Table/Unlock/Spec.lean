import M0.Runtime.Kspace.Table.Enter.Code
import M0.Code.TableDownImage
import M0.Code.TableUnlockImage
import M0.Runtime.Metadata.Borrow.Slot.Field
import M0.Runtime.Metadata.Borrow.Segment.Subword

/-! Constructor and DFS guards release a byte lock through a dynamically mapped
descriptor. Each release uses its own fence, base register and store. -/
namespace M0.Runtime.Kspace.Table.Unlock
open MachCSL M0.Early Allocation Metadata Metadata.Borrow Iris

inductive Kind where
  | child
  | root
  | cursor

def entry : Kind → PAddr
  | .child => rv_pc% KA.newKernelTable [75]
  | .root => rv_pc% KA.newKernelTable [80]
  | .cursor => rv_pc% KA.unlockCursor [84]
def exitPC : Kind → PAddr
  | .child => rv_pc% KA.newKernelTable [77]
  | .root => rv_pc% KA.newKernelTable [82]
  | .cursor => rv_pc% KA.unlockCursor [86]
def reg : Kind → BitVec 5
  | .child => 11
  | .root => 10
  | .cursor => 8
def fence : Kind → List Site
  | .child => rv_sites% KA.tableLoopSnapshot [entry .child,rv_pc% KA.newKernelTable [76]]
  | .root => rv_sites% KA.tableLoopSnapshot [entry .root,rv_pc% KA.newKernelTable [81]]
  | .cursor => rv_sites% KA.tableUnlockSnapshot [entry .cursor,rv_pc% KA.unlockCursor [85]]
def store : Kind → Binary.Row
  | .child => rv_row% KA.tableLoopSnapshot [rv_pc% KA.newKernelTable [76]]
  | .root => rv_row% KA.tableLoopSnapshot [rv_pc% KA.newKernelTable [81]]
  | .cursor => rv_row% KA.tableUnlockSnapshot [rv_pc% KA.unlockCursor [85]]
def rows (k : Kind) := code (fence k) ++ [(entry k + 4,store k)]

def flag (b : BootConfig) (a : PAddr) := Slot.pa b a 0 + 4

def released (s : State) (pa : PAddr) : State :=
  ⟨s.regs,put pa 1 0 s.mem⟩

structure Ready (b : BootConfig) (s : State) (a : PAddr) (k : Kind) : Prop where
  frame : Slot.Frame b a
  address : s.regs.get (reg k) = Slot.va a 0
  byte : Has s.mem (flag b a) 1

structure Post (s t : State) (pa : PAddr) : Prop where
  regs : t.regs = s.regs
  word : Report.Word t.mem pa 1 0
  writes : Writes s.mem t.mem pa 1

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (pa : PAddr) (k : Kind) : Binary.Contract GF where
  entry := entry k
  exitPC := exitPC k
  code := rows k
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t pa⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.Unlock
