import M0.Runtime.Metadata.Borrow.Tree.Uniform

/-! Queries for the active descriptor and its predecessor pages.
The condition for a fresh table follows from the already visited
indices and agrees with the allocator's prefix count. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured

variable {b : BootConfig} {n : Nat} {m : Model} {content : Nat → PAddr}

private theorem not_visited {width : Nat} (pos : 0 < width) :
    ¬visited b n width ((Demand.start b + n) / width) ↔
      n = 0 ∨ (Demand.start b + n) % width = 0 := by
  have div := Nat.mod_add_div (Demand.start b + n) width
  rw [Nat.mul_comm width] at div
  constructor
  · intro miss
    by_cases zero : n = 0
    · exact .inl zero
    right
    apply Classical.byContradiction
    intro nz
    apply miss
    refine ⟨n-1,by omega,Nat.div_eq_of_lt_le (by omega) ?_⟩
    rw [Nat.succ_mul]
    have rem := Nat.mod_lt (Demand.start b + n) pos
    omega
  rintro fresh ⟨j,prior,eq⟩
  have le := Nat.div_mul_le_self (Demand.start b + j) width
  rw [eq] at le
  omega

theorem Resident.missing {α : Type} {q : Option (Table α)} {r : Prop}
    (h : Resident b (q.map Table.page) r) : q = none ↔ ¬ r := by
  rw [← h.present,Option.isSome_map,Option.not_isSome_iff_eq_none]

theorem Resident.page {α : Type} {q : Option (Table α)} {r : Prop} {t : Table α}
    (h : Resident b (q.map Table.page) r) (hit : q = some t) : Page b t.page :=
  h.valid (by rw [hit]; rfl)

namespace Uniform

theorem rootMiss (h : Uniform b n m content) : m = none ↔ Demand.root n := by
  rw [h.top.missing,Demand.root]
  omega

variable {i : PAddr} {t : Top} {u : Middle} {f : Leaf}

theorem middleMiss (h : Uniform b i.toNat m content)
    (p : Plan b) (covered : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    middle m (target b i) = none ↔ Demand.middle b i.toNat := by
  rw [(h.mid _).missing,(route p covered hi).top]
  exact not_visited (by decide)

theorem lastMiss (h : Uniform b i.toNat m content)
    (p : Plan b) (covered : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    leaf m (target b i) = none ↔ Demand.last b i.toNat := by
  rw [(h.low _).missing,(route p covered hi).middle]
  exact not_visited (by decide)

theorem read (h : Uniform b n m content)
    (p : Plan b) (covered : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    lookup m (target b i) = if i.toNat < n then content i.toNat else 0 := by
  rw [h.entries,expected,(route p covered hi).leaf,Nat.add_sub_cancel_left]
  simp

theorem mapped (h : Uniform b n m content)
    (p : Plan b) (covered : Descriptor.covered b) (prior : i.toNat < n) :
    lookup m (target b i) = content i.toNat := by
  rw [h.read p covered ((loopBound p.valid).mpr (Nat.lt_of_lt_of_le prior h.bound)),ite_eq_left prior]

theorem emptySlot (h : Uniform b i.toNat m content)
    (p : Plan b) (covered : Descriptor.covered b) (hi : i < Descriptor.pages b) :
    lookup m (target b i) = 0 := by
  rw [h.read p covered hi,ite_eq_right (Nat.lt_irrefl _)]

theorem freshSlot (h : Uniform b i.toNat m content)
    (p : Plan b) (covered : Descriptor.covered b) (hi : i < Descriptor.pages b)
    (trail : Trail m (target b i) t u f) : f.get (index1 (target b i)) = 0 :=
  (trail.oldEntry rfl).symm.trans (h.emptySlot p covered hi)

end Uniform
end M0.Runtime.Metadata.Borrow.Tree
