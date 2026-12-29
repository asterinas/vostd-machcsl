import M0.Runtime.FrameAllocator.PushFront.More.Spec

/-! The buddy allocator contains one intrusive list per order. Its
links are descriptor virtual addresses, but the model remembers the
physical block addresses. The list ID is shared by all blocks of the same order. -/
namespace M0.Runtime.FrameAllocator.Lists
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)
open PushFront (field totalPA)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

structure Model where
  heads : Nat → List PAddr
  tag : Nat → PAddr
  source : PAddr
  amount : PAddr

namespace Model

def initial : Model := ⟨fun _ => [],fun _ => 0,1,0⟩

def add (m : Model) (a : PAddr) (k : Nat) : Model :=
  ⟨fun j => if k = j then a :: m.heads k else m.heads j,
   fun j => if k = j ∧ m.heads k = [] then m.source else m.tag j,
   if m.heads k = [] then m.source + 1 else m.source,m.amount + Buddy.size k⟩

/-- Count the orders with an assigned ID. Scope is the initial feed
of memory to the allocator, before any blocks have been removed. -/
def used (m : Model) : Nat → Nat
  | 0 => 0
  | n+1 => m.used n + if m.heads n = [] then 0 else 1

structure Issued (m : Model) : Prop where
  count : m.source.toNat = m.used 32 + 1
  vacant (k : Nat) (hk : k < 32) : m.heads k = [] ↔ m.tag k = 0
  below (k : Nat) (hk : k < 32) : (m.tag k).toNat < m.source.toNat
  unique (j k : Nat) (hj : j < 32) (hk : k < 32) :
    m.tag j = m.tag k → m.tag k ≠ 0 → j = k

variable {m : Model} {a : PAddr} {k : Nat}

theorem used_bound (m : Model) (n : Nat) : m.used n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [used]; split <;> omega

theorem used_add (m : Model) (a : PAddr) (k n : Nat) :
    (m.add a k).used n = m.used n + if k < n ∧ m.heads k = [] then 1 else 0 := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    rw [used,used,ih]
    by_cases eq : k = n
    · subst k
      simp only [add,ite_true,List.cons_ne_nil,ite_false,Nat.lt_succ_self,Nat.lt_irrefl,
        false_and,true_and,Nat.add_zero]
      split <;> omega
    simp only [add,ite_eq_right eq]
    have equal : k < n + 1 ↔ k < n := by omega
    simp only [equal]
    exact Nat.add_right_comm _ _ _

theorem initial_issued : Issued initial :=
  ⟨by decide +kernel,fun _ _ => ⟨fun _ => rfl,fun _ => rfl⟩,
    fun _ _ => by exact (by decide : (0 : PAddr).toNat < (1 : PAddr).toNat),
    fun _ _ _ _ _ nz => False.elim (nz rfl)⟩

namespace Issued
variable (h : Issued m)
include h

theorem source : 0 < m.source.toNat ∧ m.source.toNat ≤ 33 := by
  have eq := h.count
  have bound := m.used_bound 32
  omega

theorem nonzero : m.source ≠ 0 := fun eq => by
  have pos := h.source.1
  rw [eq] at pos
  exact Nat.not_lt_zero _ pos

theorem add (a : PAddr) (small : k < 32) : Issued (m.add a k) := by
  have step : (m.source+1).toNat = m.source.toNat+1 := by
    have upper := h.source.2
    rw [BitVec.toNat_add,show (1 : PAddr).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
  by_cases free : m.heads k = []
  · have fresh (i : Nat) (ok : i < 32) : m.source ≠ m.tag i := by
      have below := h.below i ok
      intro eq
      rw [eq] at below
      exact Nat.lt_irrefl _ below
    constructor
    · rw [used_add]
      simp only [Model.add,free,small,ite_true,and_self,step,h.count]
    · intro j ok
      by_cases eq : k = j
      · subst j; simp [Model.add,free]; exact h.nonzero
      simp [Model.add,free,eq,h.vacant j ok]
    · intro j ok
      have old := h.below j ok
      simp only [Model.add,free,and_true,ite_true,step]
      split <;> omega
    intro i j hi hj same nz
    simp only [Model.add,free,and_true] at same nz
    split at same <;> split at same
    · exact by omega
    · exact False.elim (fresh j hj same)
    · exact False.elim (fresh i hi same.symm)
    · rename_i _ ne
      exact h.unique i j hi hj same (by simpa [ne] using nz)
  constructor
  · rw [used_add]
    simp [Model.add,free,h.count]
  · intro j ok
    by_cases eq : k = j
    · subst j; simp [Model.add,free]; exact fun h0 => free ((h.vacant k ok).mpr h0)
    simp [Model.add,free,eq,h.vacant j ok]
  · intro j ok
    simpa [Model.add,free] using h.below j ok
  intro i j hi hj
  simpa [Model.add,free] using h.unique i j hi hj

end Issued
end Model
end M0.Runtime.FrameAllocator.Lists
