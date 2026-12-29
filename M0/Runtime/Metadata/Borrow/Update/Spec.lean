import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Update.Code
import M0.Runtime.Metadata.Borrow.Finish.Spec

/-! A recursive return prepares the local PteScalar before calling
from_repr. This contract does not require any particular page address,
flag value, incoming stack pointer, or previous bytes in the scratch area. -/
namespace M0.Runtime.Metadata.Borrow.Update
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open PadIntegral (Read)
open Iris Iris.BI

def tag (r : RegMap) : BitVec 8 := Store.sb.value (r.get 21)
def flags (r : RegMap) : BitVec 8 := Store.sb.value (r.get 23 + 64)
def area (sp : PAddr) := physical (sp+8)
def flagPA (sp : PAddr) := physical (sp+9)
def childPA (sp : PAddr) := physical (sp+16)

def packedMem (s : State) :=
  let sp := s.regs.get 2
  let m := put (area sp) 1 (tag s.regs) s.mem
  let m := put (flagPA sp) 1 (flags s.regs) m
  put (childPA sp) 8 (s.regs.get 18) m

def result (r : RegMap) :=
  let a := ((r.set 10 (r.get 23 + 64)).set 10 (r.get 2 + 8)).set 11 (r.get 8)
  (a.set 1 (PcRel.upper (rv_next% Dive.returnPC [6]) fromReprPC)).set 1 returnPC

def Layout (sp : PAddr) :=
  legal (sp+8) 1 imageBank = true ∧ legal (sp+9) 1 imageBank = true ∧
  legal (sp+16) 8 imageBank = true ∧
  (flagPA sp).toNat = (area sp).toNat + 1 ∧
  (childPA sp).toNat = (area sp).toNat + 8 ∧
  Walk.callee.all (fun item => decide
    (apart (area sp) 16 (physical (sp + item.2.signExtend 64)) 8)) = true

structure Ready (s : State) : Prop where
  layout : Layout (s.regs.get 2)
  first : Has s.mem (area (s.regs.get 2)) 1
  second : Has s.mem (flagPA (s.regs.get 2)) 1
  page : Has s.mem (childPA (s.regs.get 2)) 8

structure Post (s t : State) : Prop where
  regs : t.regs = result s.regs
  mem : t.mem = packedMem s
  stack : t.regs.get 2 = s.regs.get 2
  ret : t.regs.get 1 = returnPC
  ptr : t.regs.get 10 = t.regs.get 2 + 8
  level : t.regs.get 11 = s.regs.get 8
  first : Read imageBank t.mem (t.regs.get 10) 1 (tag s.regs)
  second : Read imageBank t.mem (t.regs.get 10+1) 1 (flags s.regs)
  page : Read imageBank t.mem (t.regs.get 10+8) 8 (s.regs.get 18)
  writes : Writes s.mem t.mem (area (s.regs.get 2)) 16
  saved : ∀ {r}, Finish.Ready r s → Finish.Ready r t

/-- Arguments for the first reachable call following the return
from the level-two page. The PTE itself is still unmodified. -/
structure Args (z : State) : Prop where
  ptr : z.regs.get 10 = z.regs.get 2 + 8
  level : z.regs.get 11 = 3
  ret : z.regs.get 1 = returnPC
  tag : Read imageBank z.mem (z.regs.get 10) 1 1
  flags : Read imageBank z.mem (z.regs.get 10+1) 1 0x40
  child : Read imageBank z.mem (z.regs.get 10+8) 8 KA.bootL2
  cursor : z.regs.get 19 = Walk.cursorAt KA.bootL3 510

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF where
  entry := Dive.returnPC
  exitPC := fromReprPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Update
