import M0.Runtime.Early.EarlyCheck
import MachCSL.Binary.Function

/-! Short, straight-line pieces of the borrower expose state predicates
with a pure postcondition. The lift from execution to a contract works
for every live translation resource, including marked parent PTEs. -/
namespace M0.Runtime.Metadata.Borrow.Segment
open MachCSL M0.Early M0.Mapped
open Iris Iris.BI Iris.ProofMode

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (pc pf : PAddr) (xs : List Site) (s : State)
    (post : State → Prop) : Binary.Contract GF where
  entry := pc
  exitPC := pf
  code := Early.code xs
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜post t⌝ ∗ t.own cpu

theorem valid [BootWindow] {cfg : MConf} {K : IProp GF} {bank : RamBank}
    {pc pf : PAddr} {xs : List Site} {s : State} {post : State → Prop}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : bank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (exec : ∃ t, Early.run pc s xs bank = some (pf,t) ∧ post t) :
    (contract (GF := GF) cpu pc pf xs s post).Valid phys K cpu cfg := by
  obtain ⟨t,steps,done⟩ := exec
  have path := Early.run_pathWith covered cpu cfg hc access _ _ _ _ _ steps
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply Binary.path.consequence path .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact done

end M0.Runtime.Metadata.Borrow.Segment
