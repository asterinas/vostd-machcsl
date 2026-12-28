import M0.Runtime.Transport.View

/-! Construct a common valuation of physical bytes from local inclusion
proofs. Contents beyond the end of a span are intentionally ignored. -/
namespace M0.Runtime.View
open MachCSL LeanRV64D M0.Early

set_option maxHeartbeats 1200000

def Subspan (s d : Span) :=
  (area s).inside (area d) ∧
    ∀ j < s.len, s.bytes j = d.bytes (s.base.toNat - d.base.toNat + j)

def Submem (m t : Memory) := ∀ s ∈ m, ∃ d ∈ t, Subspan s d

variable {m m' t t' : Memory} {s d : Span} {f : Bytes}

theorem Subspan.refl (s : Span) : Subspan s s := by simp [Subspan, Interval.inside]
theorem Submem.refl (m : Memory) : Submem m m := fun s h => ⟨s,h,Subspan.refl _⟩

theorem Submem.cons (hs : Subspan s d) (hm : Submem m t) : Submem (s::m) (d::t) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hr
  · exact ⟨_,List.mem_cons_self,hs⟩
  obtain ⟨v,hv,ok⟩ := hm u hr
  exact ⟨v,List.mem_cons_of_mem _ hv,ok⟩

theorem Submem.append (h : Submem m t) (k : Submem m' t') : Submem (m ++ m') (t ++ t') := by
  intro u hu
  rcases List.mem_append.mp hu with hl|hr
  · obtain ⟨v,hv,ok⟩ := h u hl
    exact ⟨v,List.mem_append_left _ hv,ok⟩
  obtain ⟨v,hv,ok⟩ := k u hr
  exact ⟨v,List.mem_append_right _ hv,ok⟩

theorem Subspan.equal {base : PAddr} {n : Nat} {x y : Bytes}
    (h : ∀ j < n, x j = y j) : Subspan ⟨base,n,x⟩ ⟨base,n,y⟩ := by
  simpa [Subspan,area,Interval.inside] using h

theorem Subspan.fits (h : Subspan s d) (hd : spanFits d f) : spanFits s f := by
  obtain ⟨inc,eq⟩ := h
  simp only [Interval.inside, area] at inc
  intro j hj
  rw [eq j hj, hd _ (by omega)]
  exact congrArg f (by omega)

theorem exists_bytes (h : separated m) : ∃ f, fits m f := by
  induction m with
  | nil => exact ⟨fun _ => 0, by simp [fits]⟩
  | cons s m ih =>
    obtain ⟨apart,sep⟩ := separated_cons.mp h
    obtain ⟨f,hf⟩ := ih sep
    let g := fun j => if s.base.toNat ≤ j ∧ j < s.base.toNat + s.len then
        s.bytes (j - s.base.toNat) else f j
    refine ⟨g,fits_cons.mpr ⟨?_,?_⟩⟩
    · intro j hj
      simp [g,hj]
    intro d hd j hj
    have bound := apart d hd
    simp only [Interval.apart,area] at bound
    have left : ¬(s.base.toNat ≤ d.base.toNat + j ∧
        d.base.toNat + j < s.base.toNat + s.len) := by omega
    simp only [g,ite_eq_right left]
    exact hf d hd j hj

theorem relate (hm : separated m) (ht : separated t) (h : Submem m t) :
    simulation.rel m t := by
  obtain ⟨f,hf⟩ := exists_bytes ht
  refine ⟨hm,ht,?_,f,?_,hf⟩
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    obtain ⟨d,hd,inc,_⟩ := h s hs
    exact ⟨_,List.mem_map_of_mem hd,inc⟩
  intro s hs
  obtain ⟨d,hd,hsub⟩ := h s hs
  exact Subspan.fits hsub (hf d hd)

end M0.Runtime.View
