import M0.Runtime.Metadata.Borrow.Tree.Trail

/-! Logical state after a contiguous prefix of descriptors. The contents
are indexed by the loop cursor. Tables are present exactly when their
virtual range already intersects the prefix, even if a word is zero. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured

def visited (b : BootConfig) (n width key : Nat) : Prop :=
  ∃ j < n, (Demand.start b + j) / width = key

def expected (b : BootConfig) (n : Nat) (content : Nat → PAddr) (q : PAddr) : PAddr :=
  if Demand.start b ≤ position q ∧ position q < Demand.start b + n then
    content (position q - Demand.start b) else 0

structure Resident (b : BootConfig) (page : Option PAddr) (required : Prop) : Prop where
  present : page.isSome = true ↔ required
  valid : ∀ {a}, page = some a → Page b a

structure Uniform (b : BootConfig) (n : Nat) (m : Model) (content : Nat → PAddr) : Prop where
  bound : n ≤ Demand.total b
  top : Resident b (m.map Table.page) (0 < n)
  mid : ∀ q, Resident b ((middle m q).map Table.page) (visited b n 262144 (index3 q))
  low : ∀ q, Resident b ((leaf m q).map Table.page) (visited b n 512 (parent q))
  entries : ∀ q, lookup m q = expected b n content q

variable {b : BootConfig} {n : Nat} {m : Model} {content : Nat → PAddr}

private theorem visited_succ (b : BootConfig) (n width key : Nat) :
    visited b (n+1) width key ↔
      key = (Demand.start b + n) / width ∨ visited b n width key := by
  constructor
  · rintro ⟨j,bound,eq⟩
    by_cases last : j = n
    · exact .inl (last ▸ eq.symm)
    exact .inr ⟨j,by omega,eq⟩
  rintro (eq|⟨j,bound,eq⟩)
  · exact ⟨n,Nat.lt_succ_self _,eq.symm⟩
  exact ⟨j,by omega,eq⟩

private theorem expected_succ {va : PAddr} (route : Route b n va) (content : Nat → PAddr)
    (q : PAddr) :
    expected b (n+1) content q =
      if position q = position va then content n else expected b n content q := by
  rw [route.leaf]
  by_cases same : position q = Demand.start b + n
  · rw [ite_eq_left same,expected,ite_eq_left (by omega),same,Nat.add_sub_cancel_left]
  rw [ite_eq_right same,expected,expected]
  split <;> split <;> first | rfl | omega

private theorem Resident.extend {old : Option PAddr} {width key : Nat} {a : PAddr}
    (h : Resident b old (visited b n width key)) (valid : Page b a) :
    Resident b (if key = (Demand.start b + n) / width then some a else old)
      (visited b (n+1) width key) := by
  rw [visited_succ]
  split
  · rename_i eq
    exact ⟨by simp [eq],fun hit => Option.some.inj hit ▸ valid⟩
  rename_i ne
  rw [or_iff_right ne]
  exact h

namespace Uniform

theorem initial (b : BootConfig) (content : Nat → PAddr) : Uniform b 0 none content := by
  refine ⟨Nat.zero_le _,⟨by simp,by simp⟩,?_,?_,?_⟩
  · intro q
    exact ⟨by simp [middle,visited],by simp [middle]⟩
  · intro q
    exact ⟨by simp [leaf,middle,visited],by simp [leaf,middle]⟩
  intro q
  rw [expected,ite_eq_right (by omega)]
  rfl

variable {va i : PAddr} {t : Top} {u : Middle} {f : Leaf}

theorem place (h : Uniform b n m content) (hi : n < Demand.total b)
    (route : Route b n va) (trail : Trail m va t u f)
    (p3 : Page b t.page) (p2 : Page b u.page) (p1 : Page b f.page) :
    Uniform b (n+1) (putValue t u f va (content n)) content := by
  refine ⟨hi,?_,?_,?_,?_⟩
  · change Resident b (some t.page) _
    exact ⟨by simp,fun hit => Option.some.inj hit ▸ p3⟩
  · intro q
    rw [trail.middlePage,route.top]
    exact (h.mid q).extend p2
  · intro q
    rw [trail.leafPage,route.middle]
    exact (h.low q).extend p1
  intro q
  rw [trail.query,h.entries,expected_succ route]

theorem advance (h : Uniform b i.toNat m content)
    (p : Plan b) (covered : Descriptor.covered b) (hi : i < Descriptor.pages b)
    (trail : Trail m (target b i) t u f)
    (p3 : Page b t.page) (p2 : Page b u.page) (p1 : Page b f.page) :
    Uniform b (i.toNat+1) (putValue t u f (target b i) (content i.toNat)) content :=
  h.place ((loopBound p.valid).mp hi) (route p covered hi) trail p3 p2 p1

end Uniform
end M0.Runtime.Metadata.Borrow.Tree
