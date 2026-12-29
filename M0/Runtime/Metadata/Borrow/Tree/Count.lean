import M0.Runtime.Metadata.Borrow.Tree.Query

/-! Count the missing links on this particular walk. Each is paid
for once, including a step that crosses several table boundaries. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured Demand

def cost (m : Model) (va : PAddr) : Nat :=
  (if m.isNone then 1 else 0) + (if (Tree.middle m va).isNone then 1 else 0) +
    (if (Tree.leaf m va).isNone then 1 else 0)

namespace Uniform

variable {b : BootConfig} {m : Model} {content : Nat → PAddr} {i : PAddr}
    (h : Uniform b i.toNat m content)
    (p : Plan b) (covered : Descriptor.covered b) (hi : i < Descriptor.pages b)

include h p hi in
theorem rootCost :
    rootLeft b i.toNat = (if m.isNone then 1 else 0) + middleLeft b i.toNat := by
  rw [rootLeft_eq ((loopBound p.valid).mp hi)]
  simp only [Option.isNone_iff_eq_none,h.rootMiss]

include h p covered hi

theorem middleCost :
    middleLeft b i.toNat =
      (if (Tree.middle m (target b i)).isNone then 1 else 0) + lastLeft b i.toNat := by
  simp only [middleLeft,Option.isNone_iff_eq_none,h.middleMiss p covered hi]

theorem lastCost :
    lastLeft b i.toNat =
      (if (Tree.leaf m (target b i)).isNone then 1 else 0) + rootLeft b (i.toNat+1) := by
  simp only [lastLeft,Option.isNone_iff_eq_none,h.lastMiss p covered hi]

theorem next_cost :
    count b (i.toNat+1) = count b i.toNat + cost m (target b i) := by
  rw [count_succ]
  simp only [cost,Option.isNone_iff_eq_none,h.rootMiss,h.middleMiss p covered hi,
    h.lastMiss p covered hi,Nat.add_assoc]

theorem remaining :
    rootLeft b i.toNat = cost m (target b i) + rootLeft b (i.toNat+1) := by
  rw [h.rootCost p hi,h.middleCost p covered hi,h.lastCost p covered hi]
  simp only [cost,Nat.add_assoc]

end Uniform
end M0.Runtime.Metadata.Borrow.Tree
