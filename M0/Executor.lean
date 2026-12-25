import MachCSL.Tactic.SymExec
import M0.PostFdtBlock

/-! A concrete executor for supervisor register and doubleword paths.
The checked address translation and Iris memory resources are supplied by
the M0 bootstrap mapping and the caller's physical slots. -/

namespace M0.Mapped
open MachCSL MachCSL.Block M0.Bare Iris

def advance (pc : Addr) (i : Row) (s : State) : Option (Addr × State) :=
  if fetchOK pc then (recover i.op).val.compute pc (i.npc pc) s.regs s.slots
  else none

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def executor (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c) : Binary.Executor State GF where
  cpu := cpu
  conf := c
  phys := phys
  translation := T cpu
  own := State.own cpu
  advance := advance
  sound := by
    intro pc pc' pf s s' t i tail h rest
    unfold advance at h
    split at h
    · rename_i hf
      have he := (recover i.op).val.sound cpu c hc pc (i.npc pc) s.regs s.slots pc' s' h
      rw [(recover i.op).property] at he
      exact step (i := i) hc he rest hf
    contradiction

end M0.Mapped
