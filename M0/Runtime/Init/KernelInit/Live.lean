import M0.Runtime.Init.KernelInit.Cpus
import M0.Runtime.Early.EarlyPreserve

/-! Conjoin a live-register predicate with the observation of a stack frame. -/
namespace M0.KernelInit
open MachCSL LeanRV64D M0.Bare M0.Early

def withReg (k : Reg) (P : Addr → Bool) (check : RegMap → Bytes → Bool)
    (r : RegMap) (xs : Bytes) : Bool := check r xs && P (r.get k)

theorem withReg_eq {k : Reg} {P : Addr → Bool} {check : RegMap → Bytes → Bool}
    {r : RegMap} {xs : Bytes} :
    withReg k P check r xs = true ↔ check r xs = true ∧ P (r.get k) = true :=
  Bool.and_eq_true_iff

theorem observe_live {k : Reg} {P : Addr → Bool} {check : RegMap → Bytes → Bool}
    {s : State} {pc pf : Addr} {sites : List Site} {rest : Memory}
    (hk : keeps k sites = true) (hp : P (s.regs.get k) = true)
    (h : observe pc s sites pf (observeFrame check) = some rest) :
    observe pc s sites pf (observeFrame (withReg k P check)) = some rest := by
  refine observe_preserves hk h ?_
  intro t ht
  simp only [observeFrame,withReg,ht,hp,Bool.and_true]
  exact id

end M0.KernelInit
