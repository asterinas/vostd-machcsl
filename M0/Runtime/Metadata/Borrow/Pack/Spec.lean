import M0.Runtime.Metadata.Borrow.Pack.Code
import M0.Runtime.Metadata.Borrow.Encode.Spec
import M0.Runtime.Metadata.Borrow.Segment.Contract

/-! The two bytes written by SH encode the pointer tag and the software
flags. The physical child address is the next aligned doubleword. -/
namespace M0.Runtime.Metadata.Borrow.Pack
open MachCSL LeanRV64D M0.Early Allocation Iris
open PadIntegral (Read)
open Reserve (Level)

def depth : Level → BitVec 12
  | .root => 4
  | .middle => 3
  | .last => 2

def start (sp : PAddr) := sp + 104
def child (sp : PAddr) := sp + 112

def result (r : RegMap) (l : Level) :=
  ((r.set 10 (start (r.get 2))).set 11 ((depth l).signExtend 64)).set 1 (storePC l)

def saved (s : State) (a : PAddr) : Memory :=
  let sp := s.regs.get 2
  put (physical (child sp)) 8 a (put (physical (start sp)) 2 1 s.mem)

def Layout (sp : PAddr) :=
  let stack : Span := ⟨initStackPA,initStackSize,fun _ => 0⟩
  legal (start sp) 2 imageBank = true ∧ legal (child sp) 8 imageBank = true ∧
  legal (start sp) 1 imageBank = true ∧ legal (start sp+1) 1 imageBank = true ∧
  stack.covers (physical (start sp)) 8 = true ∧ stack.covers (physical (child sp)) 8 = true ∧
  (physical (child sp)).toNat = (physical (start sp)).toNat + 8 ∧
  (physical (start sp+1)).toNat = (physical (start sp)).toNat + 1

structure Ready (s : State) (a : PAddr) : Prop where
  kind : s.regs.get 25 = 1
  page : s.regs.get 27 = a
  layout : Layout (s.regs.get 2)
  space : Walk.StackSpace s.mem

structure Post (s t : State) (a : PAddr) (l : Level) : Prop where
  regs : t.regs = result s.regs l
  mem : t.mem = saved s a
  ret : t.regs.get 1 = storePC l
  ptr : t.regs.get 10 = t.regs.get 2 + 104
  tag : Read imageBank t.mem (t.regs.get 10) 1 1
  attrs : Read imageBank t.mem (t.regs.get 10+1) 1 0
  page : Read imageBank t.mem (t.regs.get 10+8) 8 a
  writes : Writes s.mem t.mem (physical (start (s.regs.get 2))) 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (l : Level := .root) : Binary.Contract GF :=
  Segment.contract cpu (Commit.returnPC l) Update.fromReprPC (sites l) s (fun t => Post s t a l)

end M0.Runtime.Metadata.Borrow.Pack
