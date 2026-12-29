import M0.Code.Advance
import M0.Runtime.Metadata.Borrow.Root.Code
import M0.Runtime.Metadata.Borrow.Spec

/-! Contract at the call of `dfs_walk_on_leave`, before any PTE reads. -/
namespace M0.Runtime.Metadata.Borrow.Root
open MachCSL LeanRV64D M0.Early
open Acquire (initPC)

def satp := PagingMode.sv48.satp KA.rootPPN

def result (r : RegMap) :=
  let t := ((r.set 10 satp).set 10 (satp <<< 20)).set 9 KA.rootPageTable
  (((t.set 11 4).set 10 KA.rootPageTable).set 1 (rv_next% initPC [5])).set 1 returnPC

structure Post (s t : State) : Prop where
  regs : t.regs = result s.regs
  mem : t.mem = s.mem
  root : t.regs.get 10 = KA.rootPageTable
  level : t.regs.get 11 = 4
  ret : t.regs.get 1 = returnPC

open Iris Iris.BI

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) : Binary.Contract GF where
  entry := initPC
  exitPC := dfsPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Root
