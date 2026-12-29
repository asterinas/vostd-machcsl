import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Acquire.Code
import M0.Runtime.Metadata.Borrow.Spec

/-! A first, uncontended borrow. The CPU-local dismissal byte may
reside in any readable region selected by gp. Access to the lock word
is exclusive. There is no progress claim for contenders. -/
namespace M0.Runtime.Metadata.Borrow.Acquire
open MachCSL LeanRV64D M0.Early Allocation

def dismissed (r : RegMap) := r.get 3 + (KA.bootDismissed - KA.cpuLocal)

def prepared (r : RegMap) :=
  (((r.set 10 (PcRel.upper guardReturn table)).set 18 table).set 10 (table+8)).set 11 1

def checked (r : RegMap) :=
  (((prepared r).set 12 0).set 12 0).set 10 0

def addressed (r : RegMap) :=
  let t := ((r.set 10 (r.get 3)).set 11 (PcRel.upper (rv_next% checkPC [4]) KA.cpuLocal)).set 12 (PcRel.upper (rv_next% checkPC [5]) KA.bootDismissed)
  let u := (t.set 11 KA.cpuLocal).set 12 KA.bootDismissed
  (u.set 12 (KA.bootDismissed - KA.cpuLocal)).set 10 (dismissed r)

def result (r : RegMap) := ((addressed (checked r)).set 10 0).set 10 0

structure Ready (s : State) : Prop where
  lock : Report.Word s.mem lockPA 4 0
  covered : legal (dismissed s.regs) 1 imageBank = true
  active : Report.Word s.mem (physical (dismissed s.regs)) 1 0
  sep : apart lockPA 4 (physical (dismissed s.regs)) 1
  empty : Report.Word s.mem tagPA 8 0

structure Post (s t : State) : Prop where
  regs : t.regs = result s.regs
  mem : t.mem = put lockPA 4 1 s.mem
  held : Report.Word t.mem lockPA 4 1
  empty : Report.Word t.mem tagPA 8 0
  writes : Writes s.mem t.mem lockPA 4

open Iris Iris.BI

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF where
  entry := guardReturn
  exitPC := initPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Acquire
