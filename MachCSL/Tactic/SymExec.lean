import MachCSL.Binary.Function
import MachCSL.Tactic.Code

/-! Symbolic execution of a supplied path. An executor must prove every
successful transition using a MachCSL instruction rule. The next PC must
agree with the following row, even across jumps. Failure leaves the
remaining path as a proof obligation. -/

namespace MachCSL.Binary

variable [platform : Board] [TorRam]

open LeanRV64D Iris Iris.BI
variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  {S : Type}

structure Executor (S : Type) (GF : BundledGFunctors) {hlc : HasLC}
    [MachGS hlc GF] [CurCtx] where
  cpu : CPU
  conf : MConf
  phys : Addr → Addr
  translation : IProp GF
  own : S → IProp GF
  advance : Addr → Row → S → Option (Addr × S)
  sound : ∀ {pc pc' pf : Addr} {s s' t : S} {i : Row} {tail : Code},
    advance pc i s = some (pc', s') →
    path phys translation cpu conf pc' (own s') tail pf (own t) →
    path phys translation cpu conf pc (own s) ((pc, i) :: tail) pf (own t)

namespace Executor

def Proves (e : Executor S GF) (pc : Addr) (s : S) (code : Code) (pf : Addr) (t : S) : Prop :=
  path e.phys e.translation e.cpu e.conf pc (e.own s) code pf (e.own t)

def expectedPC (pf : Addr) : Code → Addr
  | [] => pf
  | (pc, _) :: _ => pc

theorem step {e : Executor S GF} {pc pf : Addr} {s s' t : S} {i : Row} {tail : Code}
    (h : e.advance pc i s = some (expectedPC pf tail, s'))
    (rest : e.Proves (expectedPC pf tail) s' tail pf t) : e.Proves pc s ((pc, i) :: tail) pf t :=
  e.sound h rest

theorem finish {e : Executor S GF} {pc : Addr} {s : S} : e.Proves pc s [] pc s :=
  done e.cpu e.conf pc (e.own s)

end Executor
end MachCSL.Binary

namespace MachCSL.Tactic
open Lean Meta Elab Tactic

/-- Advance one supported instruction and expose any unresolved transition.
No rule guesses a branch outcome or supplies missing memory ownership. -/
macro "machine_step" : tactic =>
  `(tactic| (apply Binary.Executor.step; first | rfl | skip))

/-- Stop at a given PC, leaving the suffix for a loop or a function contract.
The final state must match the postcondition to close an empty suffix. -/
elab "symexec_until " target:term : tactic => withMainContext do
  let stop ← address target
  repeat
    let goal ← instantiateMVars (← getMainTarget)
    unless goal.isAppOf ``Binary.Executor.Proves do
      throwError "expected an Executor.Proves goal"
    let args := goal.getAppArgs
    let pc := args[args.size - 5]!
    if ← isDefEq pc (toExpr (BitVec.ofNat 64 stop)) then
      evalTactic (← `(tactic| try exact Binary.Executor.finish))
      break
    let before := (← getGoals).length
    evalTactic (← `(tactic| machine_step))
    if (← getGoals).length != before then break

end MachCSL.Tactic
