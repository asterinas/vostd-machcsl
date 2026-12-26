import M0.Runtime.Transport.Frame

/-! Reuse symbolic site proofs on a target bank. The target need only
contain the spans of the particular proof. It can be smaller than the
reference machine even when the reference computation included stores. -/
namespace M0.Runtime.View
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 1400000

def backed (bank : RamBank) (m : Memory) :=
  ∀ p ∈ m.map area, bank.base ≤ p.start ∧ p.start + p.len ≤ bank.limit

variable {bank target : RamBank} {s t : State} {pc npc pf : Addr}

private theorem legal_of_access {m m' : Memory} {a : PAddr} {n : Nat}
    {v : Option (BitVec (8*n))} {w : BitVec (8*n)}
    (ok : backed target m) (h : legal a n bank = true)
    (acc : Early.access (physical a) n v m = some (w,m')) :
    legal a n target = true ∧ backed target m' := by
  obtain ⟨p,hp,sub⟩ := required acc
  obtain ⟨lo,hi⟩ := ok p hp
  simp only [Interval.inside] at sub
  refine ⟨?_,?_⟩
  · simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1,Nat.le_trans lo sub.1,Nat.le_trans sub.2 hi⟩
  unfold backed
  rw [shape acc]
  exact ok

theorem act_bank {op : Act} (ok : backed target s.mem)
    (h : op.run pc npc s bank = some (pf,t)) :
    op.run pc npc s target = some (pf,t) ∧ backed target t.mem := by
  cases op with
  | core op =>
    have same : op.compute pc npc s.regs [] target = op.compute pc npc s.regs [] bank := by
      cases op <;> try rfl
      all_goals simp only [Action.compute,withWord_eq,Block.lookup,Option.map_none,ite_self]
    simp only [Act.run, same] at h ⊢
    refine ⟨h,?_⟩
    obtain ⟨⟨_,_⟩,_,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact ok
  | alu d op =>
    refine ⟨h,?_⟩
    simp only [Act.run] at h
    split at h
    · contradiction
    cases h
    exact ok
  | jump d k =>
    refine ⟨h,?_⟩
    simp only [Act.run] at h
    split at h
    · split at h <;> cases h <;> exact ok
    contradiction
  | load op d rs k =>
    simp only [Act.run,Load.run,withWord_eq,applyWord_eq] at h ⊢
    split at h
    case isFalse => contradiction
    rename_i yes
    obtain ⟨hd,hl⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨_,inner,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨_,_⟩,rd,he⟩ := Option.map_eq_some_iff.mp inner
    obtain ⟨hit,still⟩ := legal_of_access ok hl rd
    cases he
    cases eq
    rw [hd,hit,rd]
    exact ⟨rfl,still⟩
  | store op rs rt k =>
    simp only [Act.run,Store.run,withWord_eq,applyWord_eq] at h ⊢
    split at h
    case isFalse => contradiction
    rename_i yes
    obtain ⟨_,inner,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨_,_⟩,wr,he⟩ := Option.map_eq_some_iff.mp inner
    obtain ⟨hit,still⟩ := legal_of_access ok yes wr
    cases he
    cases eq
    rw [hit,wr]
    exact ⟨rfl,still⟩

theorem sites_bank {xs : List Site} (ok : backed target s.mem)
    (h : Early.run pc s xs bank = some (pf,t)) : Early.run pc s xs target = some (pf,t) := by
  induction xs generalizing s pc with
  | nil => exact h
  | cons x xs ih =>
    rw [Early.run] at h ⊢
    split at h
    case isFalse => contradiction
    rename_i he
    obtain ⟨⟨q,v⟩,step,tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨out,ok'⟩ := act_bank ok step
    rw [ite_eq_left he,out,Option.bind_some]
    exact ih ok' tail

end M0.Runtime.View
