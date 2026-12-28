import M0.Runtime.Transport.Contain
import M0.Runtime.Transport.Report

/-! Transport an actual run and retain every pre-existing word outside
the small proof's memory. The frame is expressed in physical byte
coordinates, so it works with a different partition of the spans. -/
namespace M0.Runtime.View
open private M0.Runtime.Report.unchanged from M0.Runtime.TailResult
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 1000000

variable {m t u : Memory} {a b : PAddr} {n k : Nat}
    {v : Option (BitVec (8*n))} {w : BitVec (8*n)}

theorem shape (h : Early.access a n v m = some (w,t)) : t.map area = m.map area := by
  induction m generalizing t with
  | nil => contradiction
  | cons s m ih =>
    rw [Early.access] at h
    split at h
    · cases h
      cases v <;> rfl
    obtain ⟨⟨_,_⟩,out,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    simp only [List.map_cons,ih out]

theorem keep {x : BitVec (8*k)} (h : Early.access a n v m = some (w,t))
    (old : Word m b k x) (sep : M0.apart a n b k) : Word t b k x := by
  cases v with
  | none =>
    rw [M0.Runtime.Report.unchanged h]
    exact old
  | some y =>
    have eq : t = Allocation.put a n y m := by
      clear old
      induction m generalizing t with
      | nil => contradiction
      | cons s m ih =>
        rw [Early.access] at h
        rw [Allocation.put]
        split at h
        · rename_i hit
          rw [ite_eq_left hit]
          cases h
          rfl
        rename_i miss
        obtain ⟨⟨_,_⟩,out,eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        rw [ite_eq_right miss, ih out]
    rw [eq]
    exact Allocation.other old sep y

def outside (m : Memory) (b : PAddr) (k : Nat) :=
  ∀ d ∈ m.map area, d.apart ⟨b.toNat,k⟩

theorem outside_access (h : Early.access a n v m = some (w,t)) (free : outside m b k) :
    M0.apart a n b k := by
  obtain ⟨p,hp,inc⟩ := required h
  have sep := free p hp
  simp only [Interval.inside,Interval.apart] at inc sep
  unfold M0.apart
  omega

def Frame (m t u : Memory) := ∀ {b : PAddr} {k : Nat} {x : BitVec (8*k)},
  outside m b k → Word t b k x → Word u b k x

def framed (R : Simulation) (small full : Memory) : Simulation where
  rel m t := R.rel m t ∧ m.map area = small.map area ∧ Frame small full t
  access := by
    rintro m m' t a n v w ⟨rel,dom,preserved⟩ h
    obtain ⟨t',out,rel'⟩ := R.access rel h
    refine ⟨t',out,rel',(shape h).trans dom,?_⟩
    intro b k x free old
    apply keep out (preserved free old)
    apply outside_access h
    unfold outside
    rw [dom]
    exact free

theorem run {s t u : State} {pc pf : PAddr} {bank : RamBank} {blocks : Nat}
    (rel : simulation.holds s t) (exec : program.run bank pc s blocks = some (pf,u)) :
    ∃ v, program.run bank pc t blocks = some (pf,v) ∧ simulation.holds u v ∧
      Frame s.mem t.mem v.mem ∧ u.mem.map area = s.mem.map area := by
  let R := framed simulation s.mem t.mem
  have start : R.holds s t := ⟨rel.1,rel.2,rfl,fun _ h => h⟩
  obtain ⟨v,out,reg,sim,dom,pres⟩ := R.run start exec
  exact ⟨v,out,⟨reg,sim⟩,pres,dom⟩

end M0.Runtime.View
