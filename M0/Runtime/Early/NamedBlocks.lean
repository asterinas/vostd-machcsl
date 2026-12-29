import M0.Runtime.Early.EarlySchedule

/-! Handwritten paths refer to named blocks. Numeric indices are only
used at the boundary with the replay and coverage theorems. -/
namespace M0.Early

/-- A matching entry PC proposes an index. Users check the entire replay
against the named route, including the operands and the block boundaries. -/
def blockIndices (table route : Blocks) : List Nat :=
  let starts := table.map fun b => b.head?.map Site.pc
  route.map fun b => starts.idxOf (b.head?.map Site.pc)

theorem named_subset (table route : Blocks)
    (same : route.flatten = replay table (blockIndices table route)) :
    route.flatten ⊆ table.flatten := by
  rw [same]
  exact fun _ h => replay_mem _ _ h

end M0.Early
