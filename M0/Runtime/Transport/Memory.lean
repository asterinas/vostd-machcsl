import M0.Runtime.Program

/-! Relational execution of a decoded block. A second memory may contain
additional spans, or realize a partial description of the first. Only
successful accesses have to lift, preserving bytes and register results. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early

structure Simulation where
  rel : Memory → Memory → Prop
  access : ∀ {m m' t : Memory} {a : Addr} {n : Nat} {v : Option (BitVec (8*n))}
    {w : BitVec (8*n)}, rel m t → Early.access a n v m = some (w,m') →
      ∃ t', Early.access a n v t = some (w,t') ∧ rel m' t'

namespace Simulation
variable (R : Simulation)

def holds (s t : State) := s.regs = t.regs ∧ R.rel s.mem t.mem

/-- The transition must succeed with the same control transfer, and the
resulting states must again be related. -/
def respects (f : State → Option (PAddr × State)) : Prop :=
  ∀ {s t : State} {pf : PAddr} {u : State}, R.holds s t → f s = some (pf,u) →
    ∃ v, f t = some (pf,v) ∧ R.holds u v

theorem act (bank : RamBank) (pc npc : Addr) (a : Act) :
    R.respects (fun s => a.run pc npc s bank) := by
  rintro ⟨r,m⟩ ⟨r',t⟩ pf u ⟨he,hm⟩ h
  change r = r' at he
  subst r'
  cases a with
  | core op =>
    simp only [Act.run] at h ⊢
    obtain ⟨⟨dest,result⟩, ok, eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [ok]
    exact ⟨_,rfl,rfl,hm⟩
  | alu d op =>
    simp only [Act.run] at h ⊢
    split at h
    · contradiction
    rename_i hd
    rw [ite_eq_right hd]
    cases h
    exact ⟨_,rfl,rfl,hm⟩
  | jump d imm =>
    simp only [Act.run] at h ⊢
    split at h
    · rename_i ha
      rw [ite_eq_left ha]
      cases h
      split <;> exact ⟨_,rfl,rfl,hm⟩
    contradiction
  | load op d rs k =>
    simp only [Act.run, Load.run, withWord_eq, applyWord_eq] at h ⊢
    split at h
    · rename_i ok
      rw [ite_eq_left ok]
      obtain ⟨_, inner, eq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨⟨x,m'⟩, rd, rfl⟩ := Option.map_eq_some_iff.mp inner
      obtain ⟨t',read,ht⟩ := R.access hm rd
      rw [read]
      exact ⟨_,rfl,rfl,ht⟩
    contradiction
  | store op rs rt k =>
    simp only [Act.run, Store.run, withWord_eq, applyWord_eq] at h ⊢
    split at h
    · rename_i ok
      rw [ite_eq_left ok]
      obtain ⟨_, inner, eq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨⟨x,m'⟩, wr, rfl⟩ := Option.map_eq_some_iff.mp inner
      obtain ⟨t',write,ht⟩ := R.access hm wr
      rw [write]
      exact ⟨_,rfl,rfl,ht⟩
    contradiction

theorem block (bank : RamBank) (pc : PAddr) (xs : List Site) :
    R.respects (fun s => Early.run pc s xs bank) := by
  induction xs generalizing pc with
  | nil =>
    intro s t pf u rel h
    cases h
    exact ⟨t,rfl,rel⟩
  | cons x xs ih =>
    intro s t pf u rel h
    simp only [Early.run] at h ⊢
    split at h
    · rename_i ok
      rw [ite_eq_left ok]
      obtain ⟨⟨dest,m⟩, step, tail⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v,hv,rel'⟩ := R.act bank _ _ _ rel step
      dsimp only at hv
      rw [hv, Option.bind_some]
      exact ih dest rel' tail
    contradiction

end Simulation
end M0.Runtime
