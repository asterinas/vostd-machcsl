import M0.Runtime.Metadata.Borrow.Descend.Code
import M0.Runtime.Metadata.Borrow.Setup.Spec
import M0.Runtime.Metadata.Borrow.Segment.Cell

/-! The caller owns one zero entry on a new page. The mask restored
from the stack selects a doubleword in that page. On the last descent
the leaf slot is kept in s0 instead of s10. -/
namespace M0.Runtime.Metadata.Borrow.Descend
open MachCSL M0.Early Allocation Iris
open PadIntegral (Read)
open Reserve (Level)

def shift : Level → Nat
  | .root => 27
  | .middle => 18
  | .last => 9

def destReg : Level → BitVec 5
  | .last => 8
  | _ => 26

def offset (va : PAddr) (l : Level) := (va >>> shift l) &&& Setup.indexMask
def address (a va : PAddr) (l : Level) := a + offset va l
def cursor (a va : PAddr) (l : Level) := direct a + offset va l

def result (r : RegMap) (a : PAddr) (l : Level) : RegMap :=
  let t := (r.set 27 Setup.indexMask).set 10 (r.get 18 >>> shift l)
  let o := offset (r.get 18) l
  let p := cursor a (r.get 18) l
  match l with
  | .last => (((t.set 10 o).set 8 p).set 10 0).set 10 0
  | _ => (((t.set 26 o).set 26 p).set 10 0).set 11 0

structure Ready (bank : RamBank) (s : State) (a : PAddr) (l : Level) : Prop where
  base : s.regs.get 8 = direct a
  mask : Read bank s.mem (s.regs.get 2 + 80) 8 Setup.indexMask
  addr : physical (cursor a (s.regs.get 18) l) = address a (s.regs.get 18) l
  access : legal (cursor a (s.regs.get 18) l) 8 bank = true
  away : apart (address a (s.regs.get 18) l) 8 (physical (s.regs.get 2 + 80)) 8

structure Post (s t : State) (a : PAddr) (l : Level) : Prop where
  regs : t.regs = result s.regs a l
  mem : t.mem = s.mem
  slot : t.regs.get (destReg l) = cursor a (s.regs.get 18) l
  mask : t.regs.get 27 = Setup.indexMask
  keeps : ∀ i : BitVec 5, i ∉ [8,10,11,26,27] → t.regs.get i = s.regs.get i

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (a : PAddr) (l : Level) : Binary.Contract GF :=
  Segment.Cell.contract cpu (Install.exitPC l) (exitPC l) (sites l) s
    (address a (s.regs.get 18) l) 0 0 (fun t => Post s t a l)

end M0.Runtime.Metadata.Borrow.Descend
