import M0.Runtime.Kspace.Pool.Miss.Return.Spec
import M0.Runtime.Kspace.Pool.LocalReturn.Caller

/-! Return the empty result before restoring the saved registers.
The caller tests only the discriminant and skips the balancing path. -/
namespace M0.Runtime.Kspace.Pool.Miss.Return
open MachCSL M0.Early M0.Mapped Allocation
theorem run {s : State} {r : RegMap} (h : Ready s r) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s r t := by
  have ready : LocalReturn.Ready s r := by
    constructor
    · rw [h.stack]
      exact h.sp
    rw [h.stack]
    exact h.saved
  obtain ⟨t,path,done⟩ := LocalReturn.caller false ready h.ret
  exact ⟨t,path,done.a0,done.s3,(done.regs 2 (by decide)).trans h.stack,done.gp,done.regs,done.mem⟩

end M0.Runtime.Kspace.Pool.Miss.Return
