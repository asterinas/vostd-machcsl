import M0.Runtime.Early.EarlyCheck

/-! A successful straight-line replay still succeeds on a containing
physical memory bank. Neither the input spans nor their bytes change. -/
namespace M0.Early
open MachCSL LeanRV64D M0.Bare M0.Mapped

set_option maxHeartbeats 1800000

variable {small large : RamBank} {a : Addr} {n : Nat}

theorem legal_of_within (sub : small.Within large) (h : legal a n small = true) :
    legal a n large = true := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨h.1, sub.contains h.2⟩

theorem Act.run_of_within (sub : small.Within large)
    {op : Act} {pc npc dest : Addr} {s t : State}
    (h : op.run pc npc s small = some (dest,t)) : op.run pc npc s large = some (dest,t) := by
  cases op with
  | alu | jump => exact h
  | core action =>
    cases action <;> first | exact h | simp [Act.run,Action.compute,Block.lookup,withWord_eq] at h
  | load =>
    simp only [Act.run,Load.run,withWord_eq,applyWord_eq] at h ⊢
    split at h
    · rename_i good
      rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp good).1,
        legal_of_within sub (Bool.and_eq_true_iff.mp good).2⟩)]
      exact h
    contradiction
  | store =>
    simp only [Act.run,Store.run,withWord_eq,applyWord_eq] at h ⊢
    split at h
    · rename_i good
      rw [ite_eq_left (legal_of_within sub good)]
      exact h
    contradiction

theorem run_of_within (sub : small.Within large)
    {pc dest : Addr} {s t : State} {sites : List Site}
    (h : run pc s sites small = some (dest,t)) :
    run pc s sites large = some (dest,t) := by
  induction sites generalizing pc s with
  | nil => exact h
  | cons i sites ih =>
    rw [run] at h ⊢
    split at h
    · rename_i eq
      rw [ite_eq_left eq]
      obtain ⟨⟨q,u⟩,hop,rest⟩ := Option.bind_eq_some_iff.mp h
      exact Option.bind_eq_some_iff.mpr ⟨(q,u),Act.run_of_within sub hop,ih rest⟩
    contradiction

end M0.Early
