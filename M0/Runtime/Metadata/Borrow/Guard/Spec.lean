import M0.Runtime.Metadata.Borrow.Guard.Code
import M0.Runtime.Metadata.Borrow.Spec

/-! Contract of `inc_guard_count` for disabled supervisor interrupts.
The per-CPU base, return address and previous word are caller parameters.
The update is modulo 2^32, including when the high bit is set. -/
namespace M0.Runtime.Metadata.Borrow.Guard
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation

def counter (r : RegMap) := r.get 3 + 0x578

def addressRegs (r : RegMap) :=
  let t := ((r.set 10 0).set 10 (r.get 3)).set 11 (guardPC+10+0x23000)
  let u := ((t.set 12 (guardPC+14+0x24000)).set 11 (guardPC+10+0x23000+0x438)).set
    12 (guardPC+14+0x24000+(-0x654))
  (u.set 12 0x578).set 10 (counter r)

def result (r : RegMap) (x : BitVec 32) :=
  ((addressRegs r).set 11 (x.signExtend 64)).set 11 (x.signExtend 64 + 1)

structure Ready (x : BitVec 32) (s : State) : Prop where
  covered : legal (counter s.regs) 4 imageBank = true
  word : Report.Word s.mem (physical (counter s.regs)) 4 x

structure Post (x : BitVec 32) (s t : State) : Prop where
  regs : t.regs = result s.regs x
  mem : t.mem = put (physical (counter s.regs)) 4 (x+1) s.mem
  updated : Report.Word t.mem (physical (counter s.regs)) 4 (x+1)
  writes : Writes s.mem t.mem (physical (counter s.regs)) 4

open Iris Iris.BI

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (x : BitVec 32) (s : State) : Binary.Contract GF where
  entry := guardPC
  exitPC := jumpPc (s.regs.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post x s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Guard
