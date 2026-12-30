import M0.Runtime.Kspace.Cache.Batch.Spec

/-! The precondition for the stores concerns addresses only. The
cache count and all seven payloads are recovered from concrete SDs. -/
namespace M0.Runtime.Kspace.Cache.Batch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Report (Word)
open PadIntegral (Read core load branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

variable {s : State} {base a : PAddr} {hit : Bool}

def memory (s : State) (base a : PAddr) (hit : Bool) :=
  install s.mem (released base a hit)

private theorem addresses (base a : PAddr) :
    (released base a true).map Prod.fst = (released base 0 true).map Prod.fst := rfl

theorem Layout.borrow (l : Layout base) : Early.legal base 8 imageBank = true :=
  l.legal _ (by simp [released,cells])

theorem Layout.away (l : Layout base) :
    ∀ x ∈ cells base a, M0.apart (physical base) 8 (physical x.1) 8 := by
  have sep := l.apart
  rw [← addresses base a] at sep
  simp only [released,ite_true,List.map_append,List.pairwise_append] at sep
  exact fun _ mem => sep.2.2 _ (List.mem_map_of_mem mem) base List.mem_cons_self

theorem Layout.apartCount (l : Layout base) : M0.apart (physical base) 8 (physical (count base)) 8 :=
  l.away (a := 0) (count base,7) (List.mem_append_right _ List.mem_cons_self)

theorem Ready.stores (h : Ready s base a true) : CanStore s.mem (cells base a) := by
  intro v hv
  have all : v ∈ (released base 0 true).map Prod.fst := by
    rw [← addresses base a,released,ite_eq_left (rfl : true = true),List.map_append]
    exact List.mem_append_left _ hv
  refine ⟨h.layout.legal _ all,?_⟩
  simp only [cells,head,tail,List.map_append,List.mem_append,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with ((rfl|rfl|rfl|rfl)|(rfl|rfl|rfl))|rfl
  · exact h.slots rfl 0
  · exact h.slots rfl 1
  · exact h.slots rfl 2
  · exact h.slots rfl 3
  · exact h.slots rfl 4
  · exact h.slots rfl 5
  · exact h.slots rfl 6
  exact ⟨_,h.empty⟩

theorem Ready.writes (h : Ready s base a hit) :
    Writes s.mem (memory s base a hit) (physical base) 112 := by
  refine ⟨installed _ _,?_⟩
  intro p k x old sep
  apply preserve _ old
  intro item hi
  have bound : item.1 ∈ (released base 0 true).map Prod.fst := by
    rw [← addresses base a]
    cases hit
    · simp only [released,Bool.false_eq_true,ite_false,List.nil_append] at hi
      simp only [released,ite_true,List.map_append]
      exact List.mem_append_right _ (List.mem_map_of_mem hi)
    exact List.mem_map_of_mem hi
  have inside := h.layout.bounds _ bound
  unfold apart at *
  omega

theorem Ready.borrowAfter (h : Ready s base a hit) :
    Word (install s.mem (if hit then cells base a else [])) (physical base) 8 (-1) := by
  cases hit
  · exact h.borrow
  exact preserve _ h.borrow (fun _ hx => by
    have sep := h.layout.away (a := a) _ hx
    unfold apart at *
    omega)

theorem Ready.all (h : Ready s base a true) :
    ∀ x ∈ released base a true, Word (memory s base a true) (physical x.1) 8 x.2 := by
  apply saved _ (by rw [addresses]; exact h.layout.apart)
  intro v hv
  refine ⟨h.layout.legal _ (by rw [← addresses base a]; exact hv),?_⟩
  simp only [released,ite_true,List.map_append,List.mem_append,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with h1|rfl
  · exact (h.stores _ h1).2
  exact ⟨_,h.borrow⟩

theorem Ready.pages (h : Ready s base a true) (i : Fin 7) :
    Word (memory s base a true) (physical (pageVA base i)) 8 (value a i) := by
  have item : (pageVA base i,value a i) ∈ released base a true := by
    have step : ∀ j : Fin 7, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide
    rcases step i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [released,cells,head,tail]
  exact h.all _ item

end M0.Runtime.Kspace.Cache.Batch
