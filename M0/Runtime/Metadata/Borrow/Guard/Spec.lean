import M0.Runtime.Metadata.Borrow.Guard.Code
import M0.Runtime.Metadata.Borrow.Spec

/-! Contract of the two preemption helpers for disabled supervisor interrupts.
The per-CPU base, return address and previous word are caller parameters.
The update is modulo 2^32, including when the high bit is set. -/
namespace M0.Runtime.Metadata.Borrow.Guard
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation

def counter (r : RegMap) := r.get 3 + (KA.preemptInfo - KA.cpuLocal)

def addressRegsAt (d : Direction) (r : RegMap) :=
  let t := ((r.set 10 0).set 10 (r.get 3)).set 11 (PcRel.upper (pc d+10) KA.cpuLocal)
  let u := ((t.set 12 (PcRel.upper (pc d+14) KA.preemptInfo)).set 11 (KA.cpuLocal)).set
    12 KA.preemptInfo
  (u.set 12 (KA.preemptInfo - KA.cpuLocal)).set 10 (counter r)

def resultAt (d : Direction) (r : RegMap) (x : BitVec 32) :=
  ((addressRegsAt d r).set 11 (x.signExtend 64)).set 11 (x.signExtend 64 + (delta d).signExtend 64)

def changed (d : Direction) (x : BitVec 32) := x + (delta d).signExtend 32

def addressRegs := addressRegsAt .enter
def result := resultAt .enter

structure Ready (x : BitVec 32) (s : State) : Prop where
  covered : legal (counter s.regs) 4 imageBank = true
  word : Report.Word s.mem (physical (counter s.regs)) 4 x

structure PostAt (d : Direction) (x : BitVec 32) (s t : State) : Prop where
  regs : t.regs = resultAt d s.regs x
  mem : t.mem = put (physical (counter s.regs)) 4 (changed d x) s.mem
  updated : Report.Word t.mem (physical (counter s.regs)) 4 (changed d x)
  writes : Writes s.mem t.mem (physical (counter s.regs)) 4

abbrev Post := PostAt .enter

open Iris Iris.BI

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (d : Direction) (x : BitVec 32) (s : State) : Binary.Contract GF where
  entry := pc d
  exitPC := jumpPc (s.regs.get 1)
  code := rowsAt d
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜PostAt d x s t⌝ ∗ t.own cpu

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (x : BitVec 32) (s : State) : Binary.Contract GF :=
  contractAt cpu .enter x s

end M0.Runtime.Metadata.Borrow.Guard
