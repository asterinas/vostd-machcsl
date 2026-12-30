import M0.Runtime.FrameAllocator.Lists.Model

/-! List IDs outlive the last removal from a bucket. The allocator's
initial feed has a stronger invariant, but after a pop it only follows
that an unassigned bucket is empty. The ID generator is shared by
all pools, so advancing the generator in another pool is permitted. -/
namespace M0.Runtime.Kspace.Pool.Stock
open MachCSL FrameAllocator
open FrameAllocator.Lists (Model)

structure Live (m : Model) (capacity : Nat := 32) : Prop where
  positive : 0 < m.source.toNat
  vacant (k : Nat) (hk : k < capacity) : m.tag k = 0 → m.heads k = []
  below (k : Nat) (hk : k < capacity) : (m.tag k).toNat < m.source.toNat
  unique (j k : Nat) (hj : j < capacity) (hk : k < capacity) :
    m.tag j = m.tag k → m.tag k ≠ 0 → j = k

def pop (m : Model) (k : Nat) : Model :=
  { m with heads := fun j => if k = j then (m.heads k).tail else m.heads j }

/-- A split re-enlists the right half without changing the total.
An existing bucket ID is reused, even when the list was empty. -/
def insert (m : Model) (a : PAddr) (k : Nat) : Model :=
  { m with
    heads := fun j => if k = j then a :: m.heads k else m.heads j
    tag := fun j => if k = j ∧ m.tag k = 0 then m.source else m.tag j
    source := if m.tag k = 0 then m.source + 1 else m.source }

def debit (m : Model) (req : Nat) : Model :=
  { m with amount := m.amount - Buddy.size req }

namespace Live
variable {m : Model} {n : Nat}

theorem ofIssued (issued : m.Issued) : Live m :=
  ⟨issued.source.1,fun k hk => (issued.vacant k hk).mpr,issued.below,issued.unique⟩

variable (h : Live m n)
include h

theorem nonzero : m.source ≠ 0 := by
  intro eq
  have pos := h.positive
  rw [eq] at pos
  exact Nat.not_lt_zero _ pos

theorem pop (k : Nat) : Live (Stock.pop m k) n := by
  refine ⟨h.positive,?_,h.below,h.unique⟩
  intro j hj eq
  have empty := h.vacant j hj eq
  by_cases e : k = j
  · subst j; simp [Stock.pop,empty]
  simp [Stock.pop,e,empty]

theorem debit (req : Nat) : Live (Stock.debit m req) n :=
  ⟨h.positive,h.vacant,h.below,h.unique⟩

theorem advance {id : PAddr} (le : m.source.toNat ≤ id.toNat) :
    Live {m with source := id} n :=
  ⟨Nat.lt_of_lt_of_le h.positive le,h.vacant,
    fun k hk => Nat.lt_of_lt_of_le (h.below k hk) le,h.unique⟩

theorem insert (a : PAddr) (k : Nat)
    (room : m.tag k = 0 → m.source.toNat + 1 < 2^64) : Live (Stock.insert m a k) n := by
  by_cases free : m.tag k = 0
  · have step : (m.source+1).toNat = m.source.toNat+1 := by
      rw [BitVec.toNat_add,show (1 : PAddr).toNat = 1 by rfl,Nat.mod_eq_of_lt (room free)]
    have fresh (i : Nat) (ok : i < n) : m.source ≠ m.tag i := by
      have below := h.below i ok
      intro eq
      rw [eq] at below
      exact Nat.lt_irrefl _ below
    constructor
    · simp only [Stock.insert,free,ite_true,step]; omega
    · intro j ok
      by_cases eq : k = j
      · subst j; simp [Stock.insert,free]; exact h.nonzero
      simpa [Stock.insert,eq] using h.vacant j ok
    · intro j ok
      have old := h.below j ok
      simp only [Stock.insert,free,and_true,ite_true,step]
      split <;> omega
    intro i j hi hj same nz
    simp only [Stock.insert,free,and_true] at same nz
    split at same <;> split at same
    · exact by omega
    · exact False.elim (fresh j hj same)
    · exact False.elim (fresh i hi same.symm)
    · rename_i _ ne
      exact h.unique i j hi hj same (by simpa [ne] using nz)
  constructor
  · simpa only [Stock.insert,free,and_false,ite_false] using h.positive
  · intro j ok
    by_cases eq : k = j
    · subst j; simp only [Stock.insert,free,and_false,ite_false]; exact False.elim
    simpa [Stock.insert,eq] using h.vacant j ok
  · intro j ok
    simpa only [Stock.insert,free,and_false,ite_false] using h.below j ok
  intro i j hi hj
  simpa only [Stock.insert,free,and_false,ite_false] using h.unique i j hi hj

end Live
end M0.Runtime.Kspace.Pool.Stock
