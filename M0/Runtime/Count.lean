import M0.Runtime.Input

namespace M0.Runtime
open MachCSL

private theorem word_bound (dt : File) (off : Nat) : Fdt.word dt off < 2^32 := by
  have hb (k : Nat) : dt.byte k < 256 := by
    unfold Binary.File.byte
    split
    · exact Nat.mod_lt _ (by decide)
    · decide
  have h0 := hb (off+0)
  have h1 := hb (off+1)
  have h2 := hb (off+2)
  have h3 := hb (off+3)
  simp only [Fdt.word, Fdt.be]
  omega

namespace Fdt

private theorem close_bound {s t : PartialTree} {node : Node} {stack : List Node}
    (h : close s node stack = some t) : t.children.length ≤ s.children.length + 1 := by
  unfold close at h
  split at h
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact Nat.le_succ _
  · split at h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj h
      exact Nat.le_succ _
    · split at h
      · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
        obtain rfl := Option.some.inj h
        exact Nat.le_succ _
      · obtain rfl := Option.some.inj h
        exact Nat.le_succ _
  · split at h <;> obtain rfl := Option.some.inj h <;> simp
  · obtain rfl := Option.some.inj h
    exact Nat.le_succ _

private theorem walk_bound {dt : File} {h : Header} {pos : Nat} {stack : List Node}
    {s : PartialTree} {t : Tree} {fuel : Nat}
    (ok : walk dt h pos stack s fuel = some t) :
    t.children.length ≤ s.children.length + fuel := by
  induction fuel generalizing s pos stack with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk.eq_def] at ok
    dsimp only at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · iterate 2 obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      exact Nat.le_succ_of_le (ih ok)
    · split at ok
      · obtain ⟨_,hc,ok⟩ := Option.bind_eq_some_iff.mp ok
        have := close_bound hc
        have := ih ok
        omega
      · contradiction
    · split at ok
      · iterate 4 obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
        exact Nat.le_succ_of_le (ih ok)
      · contradiction
    · exact Nat.le_succ_of_le (ih ok)
    · iterate 4 obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain rfl := Option.some.inj ok
      simp
    · contradiction

private theorem parse_bound {dt : File} {t : Tree} (ok : parse dt = some t) :
    t.children.length < 2^32 := by
  obtain ⟨h,hh,hw⟩ := Option.bind_eq_some_iff.mp ok
  have hb : t.children.length ≤ 0 + ((h.stop - h.start) / 4) := walk_bound hw
  unfold header at hh
  obtain ⟨_,hn,hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨_,_,hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨_,he,hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain rfl := Option.some.inj hh
  simp only [guard, pure, Pure.pure] at hn he
  split at hn <;> try contradiction
  split at he <;> try contradiction
  have hl := word_bound dt 4
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at *
  omega

private theorem hartId_bound {dt : File} {node : Node} {id : Nat}
    (h : hartId dt node = some id) : id < 2^32 := by
  unfold hartId at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  case' isTrue => iterate 2 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  all_goals
    iterate 4 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    unfold cell at h
    iterate 2 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj h
    exact word_bound _ _

end Fdt

/-- A single reg cell bounds each ID independently of the CPU count. -/
theorem Input.hartId_bound {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) (k : Fin i.config.harts) : (i.hart k).val < 2^32 := by
  have mem : (i.hart k).val ∈ i.resources.ids := List.get_mem _ _
  obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.mp i.decoded
  unfold Fdt.resources at h
  iterate 4 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h] at mem
  obtain ⟨_, _, hd⟩ := List.mem_filterMap.mp mem
  exact Fdt.hartId_bound hd

/-- Each candidate CPU node consumes a structure token. The FDT's
32-bit total length bounds even the count before it is filtered. -/
theorem Input.count {m : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input m dt pa fw) : 0 < i.config.harts ∧ i.config.harts < 2^32 := by
  refine ⟨i.supported.valid.hartsPos, ?_⟩
  change i.resources.ids.length < _
  obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp i.decoded
  unfold Fdt.resources at h
  iterate 4 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  rw [← Option.some.inj h]
  exact Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) (Fdt.parse_bound ht)

end M0.Runtime
