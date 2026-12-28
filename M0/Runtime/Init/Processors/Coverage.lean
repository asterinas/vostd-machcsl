import M0.Runtime.Init.Logger
import M0.Runtime.Init.Processors.Bsp
import M0.Runtime.Init.KernelInit.Processors

/-! count_processors reuses FDT blocks and the aligned copy. Its
candidate blocks 4 through 13 are exactly the copy rows already owned. -/
namespace M0.Processors
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Rust M0.Early M0.Regions

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

def candidates := KernelInit.Processors.Sites.all

def beforeCopy := candidates.take 4
def copyBlocks := (candidates.drop 4).take 10
def afterCopy := candidates.drop 14
def traversal := code beforeCopy.flatten ++ code afterCopy.flatten
def extraRows := traversal ++ Bsp.rows
def allRows := Logger.allRows ++ extraRows

theorem copy_same : code copyBlocks.flatten = Copy.rows := by rfl

theorem split_sites : code candidates.flatten =
    (code beforeCopy.flatten ++ Copy.rows) ++ code afterCopy.flatten := by
  rw [show candidates = (beforeCopy ++ copyBlocks) ++ afterCopy by rfl,
    List.flatten_append, List.flatten_append, code, List.map_append, List.map_append]
  rfl

private theorem extend_table (xs ys : Blocks) (idx : List Nat) :
    ∀ x ∈ code (replay xs idx), x ∈ code (replay (xs ++ ys) idx) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨n,hn,hm⟩ := List.mem_flatMap.mp hi
  refine List.mem_map.mpr ⟨i, List.mem_flatMap.mpr ⟨n,hn,?_⟩,rfl⟩
  by_cases h : n < xs.length
  · rw [List.getElem?_append_left h]
    exact hm
  simp [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hm

/-- Only count sites visited by the two certificates actually used in
the proof. The aligned copy in between has its own contract. -/
theorem visited : ∀ x ∈ traversal, x ∈ code KernelInit.Processors.before ∨
    x ∈ code KernelInit.Processors.after := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · left
    rw [KernelInit.Processors.before, KernelInit.Processors.table,
      show KernelInit.Processors.Sites.all = beforeCopy ++ candidates.drop 4 by rfl,
      ← List.append_assoc]
    apply extend_table
    exact KernelInit.used _ beforeCopy _ (by decide +kernel) x h
  · right
    rw [KernelInit.Processors.after, KernelInit.Processors.table,
      show KernelInit.Processors.Sites.all = candidates.take 14 ++ afterCopy by rfl,
      ← List.append_assoc]
    exact KernelInit.used _ afterCopy _ (by decide +kernel) x h

theorem counts : traversal.length = 301 ∧ extraRows.length = 333 := by decide +kernel

theorem earlier : ∀ x ∈ KernelInit.allRows, x ∈ Logger.allRows := by
  intro x hx
  simp only [Logger.allRows, Allocator.allRows, Extensions.allRows, List.mem_append]
  exact .inl (.inl (.inl hx))

theorem previousCopy : ∀ x ∈ Copy.rows, x ∈ Logger.allRows := by
  intro x hx
  apply earlier
  simp only [KernelInit.allRows, Publish.allRows, Normalize.allRows, List.mem_append]
  exact .inl (.inl (.inl (Normalize.copyCovered x hx)))

theorem copyCovered : ∀ x ∈ Copy.rows, x ∈ allRows :=
  fun _ h => List.mem_append.mpr (.inl (previousCopy _ h))

theorem covered : ∀ x ∈ code KernelInit.Processors.table.flatten, x ∈ allRows := by
  intro x hx
  rw [KernelInit.Processors.table, List.flatten_append, code, List.map_append] at hx
  simp only [allRows,extraRows,traversal,List.mem_append]
  rcases List.mem_append.mp hx with h | h
  · exact .inl (earlier _ (KernelInit.covered x h))
  change x ∈ code candidates.flatten at h
  rw [split_sites] at h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · exact .inr (.inl (.inl h))
  · exact .inl (previousCopy x h)
  · exact .inr (.inl (.inr h))

theorem bspCovered : ∀ x ∈ Bsp.rows, x ∈ allRows :=
  fun _ h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))

end M0.Processors
