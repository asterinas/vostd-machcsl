import M0.Runtime.Metadata.Borrow.Finish.Code
import M0.Runtime.Metadata.Borrow.Walk.Spec
import M0.Runtime.PadIntegral.Spec

/-! The caller supplies the original register values and the live
spill slots. No assumptions about page contents or the DTB are needed. -/
namespace M0.Runtime.Metadata.Borrow.Finish
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation
open Iris Iris.BI

def restored (r q : RegMap) : Saves → RegMap
  | [] => q
  | (k,_) :: rest => restored r (q.set k (r.get k)) rest

def result (r q : RegMap) := (restored r q Walk.callee).set 2 (r.get 2)

structure Ready (r : RegMap) (s : State) : Prop where
  sp : s.regs.get 2 = r.get 2 + (-96)
  saved : ∀ item ∈ Walk.callee, PadIntegral.Read imageBank s.mem
    (s.regs.get 2 + item.2.signExtend 64) 8 (r.get item.1)

structure Post (r : RegMap) (s t : State) : Prop where
  regs : t.regs = result r s.regs
  stack : t.regs.get 2 = r.get 2
  saved : ∀ item ∈ Walk.callee, t.regs.get item.1 = r.get item.1
  mem : t.mem = s.mem

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (r : RegMap) (s : State) : Binary.Contract GF where
  entry := Skip.exitPC
  exitPC := jumpPc (r.get 1)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post r s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Borrow.Finish
