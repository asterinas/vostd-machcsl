import M0.Runtime.Uniform
import M0.Runtime.Allocation.Before

/-! Separate the owned spans for all legal RAM sizes and hart counts.
The variable AP arena and the DTB lie beyond the fixed image. The
interpreter's span order remains the same in the conclusion. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D M0.Early M0.Runtime.View M0.Regions.Normalize

set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

private theorem insertRange {xs ys : List Interval} {p : Interval}
    (sep : (xs ++ ys).Pairwise Interval.apart)
    (free : ∀ q ∈ xs ++ ys, q.start + q.len ≤ p.start) :
    (xs ++ p::ys).Pairwise Interval.apart := by
  obtain ⟨left,right,both⟩ := List.pairwise_append.mp sep
  refine List.pairwise_append.mpr ⟨left,List.pairwise_cons.mpr ⟨?_,right⟩,?_⟩
  · exact fun _ h => Or.inr (free _ (List.mem_append_right _ h))
  intro x hx y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact Or.inl (free _ (List.mem_append_left _ hx))
  exact both x hx y hy

private theorem insertBoth {head tree : Interval} {base size : Nat} {rest : List Interval}
    (parts : rest = rest.take 9 ++ ⟨base,size⟩::rest.drop 10)
    (sep : (head :: (rest.take 9 ++ rest.drop 10)).Pairwise Interval.apart)
    (low : (head :: (rest.take 9 ++ rest.drop 10)).all (fun p => decide
      (p.start + p.len ≤ base)) = true)
    (hi : base + size ≤ tree.start) :
    (head :: tree :: rest).Pairwise Interval.apart := by
  have fixed : ∀ q ∈ head :: (rest.take 9 ++ rest.drop 10), q.start + q.len ≤ base :=
    fun q h => of_decide_eq_true (List.all_eq_true.mp low q h)
  rw [parts]
  apply insertRange (xs := [head])
  · exact insertRange (xs := head :: rest.take 9) sep fixed
  intro q h
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at h
  rcases h with rfl|hx|rfl|hy
  · exact Nat.le_trans (fixed _ List.mem_cons_self) (by omega)
  · exact Nat.le_trans (fixed _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) (by omega)
  · exact hi
  exact Nat.le_trans (fixed _ (List.mem_cons_of_mem _ (List.mem_append_right _ hy))) (by omega)

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

private theorem apEnd (space : metaStart i.config ≤ i.config.dtbStart) :
    Tail.apPA.toNat + Tail.apSize i.config ≤ pa.toNat := by
  have addr : pa.toNat = i.config.dtbStart :=
    (congrArg BitVec.toNat i.address.symm).trans i.supported.valid.dtb_toNat
  rw [Tail.apEnd,addr]
  exact space

theorem separatedBody (img : Image) (ra : PAddr) (r q : RegMap)
    (space : metaStart i.config ≤ i.config.dtbStart) : View.separated (i.tailBody img ra r q) := by
  simp only [View.separated,tailBody,List.map_cons,List.map_nil,area]
  apply insertBoth (base := Tail.apPA.toNat) (size := Tail.apSize i.config)
  · rfl
  · simp only [List.take,List.drop]
    decide +kernel
  · simp only [List.take,List.drop]
    decide +kernel
  exact i.apEnd space

theorem separatedStart (k : Fin i.config.harts) (img : Image)
    (space : metaStart i.config ≤ i.config.dtbStart) : View.separated (i.tailStart k img (i.handoffFile k)).mem := by
  simp only [View.separated,tailStart,tailMem,tailSpans,tailBody,hartSpan,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append,area]
  apply insertBoth (base := Tail.apPA.toNat) (size := Tail.apSize i.config)
  · rfl
  · simp only [List.take,List.drop]
    decide +kernel
  · simp only [List.take,List.drop]
    decide +kernel
  exact i.apEnd space

end M0.Runtime.Input
