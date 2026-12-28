import M0.Runtime.Metadata.Borrow.Publish.Code
import M0.Runtime.Metadata.Borrow.Spec

/-! Dynamic inputs are the initial lock and tag, a writable root slot,
and the two restored registers. The table can be relocated within the
image bank. Its actual layout is used by default at the call site. -/
namespace M0.Runtime.Metadata.Borrow.Publish
open MachCSL M0.Early Allocation
open Iris Iris.BI

structure Layout where
  base : PAddr
  first : legal (base+16) 8 imageBank = true
  second : legal (base+24) 8 imageBank = true
  adjacent : physical (base+24) = physical (base+16) + 8
  nowrap : (physical (base+16) + 8).toNat = (physical (base+16)).toNat + 8
  sep : apart (physical (base+16)) 16 (physical (base+8)) 4

def Layout.tagPA (l : Layout) := physical (l.base+16)
def Layout.lockPA (l : Layout) := physical (l.base+8)

def linked : Layout :=
  ⟨Acquire.table,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

structure Ready (s : State) (pa : PAddr) (l : Layout := linked) : Prop where
  root : s.regs.get 9 = pa
  table : s.regs.get 18 = l.base
  slot : Has s.mem (l.tagPA+8) 8
  empty : Report.Word s.mem l.tagPA 8 0
  held : Report.Word s.mem l.lockPA 4 1

def installed (l : Layout) (m : Memory) (pa : PAddr) :=
  put (l.tagPA+8) 8 pa (put l.tagPA 8 1 m)

structure Post (s t : State) (pa : PAddr) (l : Layout := linked) : Prop where
  regs : t.regs = s.regs.set 10 1
  mem : t.mem = installed l s.mem pa
  held : Report.Word t.mem l.lockPA 4 1
  tag : Report.Word t.mem l.tagPA 8 1
  root : Report.Word t.mem (l.tagPA+8) 8 pa
  writes : Writes s.mem t.mem l.tagPA 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (pa : PAddr) (l : Layout := linked) : Binary.Contract GF where
  entry := Root.returnPC
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t pa l⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Publish
