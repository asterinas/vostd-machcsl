import M0.Runtime.Metadata.Borrow.Captured.Supply

/-! Count only page-table frames reachable through the bootstrap
linear mapping. A successful physical allocation may be outside that
window. A failed one leaves the cursor pair unchanged. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL M0.Allocator Pools Allocation

set_option maxHeartbeats 700000
set_option maxRecDepth 16384

def directBytes (s : Cursors) :=
  (s.low.limit.toNat - s.low.tail.toNat) +
    (min s.high.limit.toNat linearLimit - s.high.tail.toNat)

def Direct (e : Cursors.Event) : Prop :=
  ∃ a, e.address = some a ∧ a.toNat + e.size ≤ linearLimit

variable {b : BootConfig} {s : Cursors} {r : FreeRAM} {a : PAddr} {k : Nat}

namespace Supply

theorem lowBound (h : Supply b s r) : s.low.limit.toNat ≤ linearLimit := by
  rw [h.low]
  exact Nat.le_trans (Arena.ofBoot b).below (by decide)

theorem one (h : Supply b s r) :
    (∃ a, (s.step 4096).1 = some a ∧ a.toNat + 4096 ≤ linearLimit) ↔
    4096 ≤ directBytes s := by
  have bound := h.lowBound
  have start := h.valid.low.aligned
  have stop := h.valid.low.endAligned
  have order := h.valid.low.ordered
  unfold directBytes
  by_cases low : s.low.tail.toNat + 4096 ≤ s.low.limit.toNat
  · rw [Cursors.stepLow low]
    exact iff_of_true ⟨_,rfl,Nat.le_trans low bound⟩ (by omega)
  by_cases high : s.high.tail.toNat + 4096 ≤ s.high.limit.toNat
  · rw [Cursors.stepHigh (Nat.lt_of_not_le low) high]
    simp only [Option.some.injEq,exists_eq_left']
    omega
  rw [Cursors.stepFail (Nat.lt_of_not_le low) (Nat.lt_of_not_le high)]
  exact iff_of_false (by rintro ⟨_,eq,_⟩; contradiction) (by omega)

theorem spent (h : Supply b s r) (hit : (s.step 4096).1 = some a)
    (mapped : a.toNat + 4096 ≤ linearLimit) :
    directBytes (s.step 4096).2 + 4096 = directBytes s := by
  by_cases low : s.low.tail.toNat + 4096 ≤ s.low.limit.toNat
  · have fits : s.low.Fits s.low.tail 4096 :=
      ⟨Nat.le_refl _,h.valid.low.aligned,pageSize.1,pageSize.2,low⟩
    rw [Cursors.stepLow low]
    dsimp only [directBytes]
    rw [fits.noWrap]
    unfold Cursor.advance
    dsimp only
    omega
  by_cases high : s.high.tail.toNat + 4096 ≤ s.high.limit.toNat
  · have fits : s.high.Fits s.high.tail 4096 :=
      ⟨Nat.le_refl _,h.valid.upper.2.1,pageSize.1,pageSize.2,high⟩
    rw [Cursors.stepHigh (Nat.lt_of_not_le low) high] at hit ⊢
    cases Option.some.inj hit
    dsimp only [directBytes]
    rw [fits.noWrap]
    unfold Cursor.advance
    dsimp only
    omega
  exact absurd hit (by rw [Cursors.stepFail (Nat.lt_of_not_le low) (Nat.lt_of_not_le high)]; simp)

/-- Exact condition for every request to succeed and every byte of
each returned page to be mapped. The two pools can be used together. -/
theorem directPages (h : Supply b s r) (k : Nat) :
    (∀ e ∈ (s.run (List.replicate k 4096)).1, Direct e) ↔
    k * 4096 ≤ directBytes s := by
  induction k generalizing s r with
  | zero => simp [Cursors.run]
  | succ k ih =>
    rw [List.replicate_succ,Cursors.run]
    dsimp only
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨⟨a,hit,bound⟩,rest⟩
      have before := h.spent hit bound
      have after := (ih (h.next hit)).mp rest
      omega
    intro space
    obtain ⟨a,hit,bound⟩ := h.one.mpr (by omega)
    have before := h.spent hit bound
    exact ⟨⟨a,hit,bound⟩,(ih (h.next hit)).mpr (by omega)⟩

/-- The physical capacity test includes pages outside the direct map. -/
theorem physicalPages (h : Supply b s r) (k : Nat) :
    Cursors.Success (s.run (List.replicate k 4096)).1 ↔ k * 4096 ≤ s.space := by
  refine ⟨?_,h.valid.pages⟩
  intro ok
  have paid := h.valid.total (List.replicate k 4096)
    (fun n hn => (List.mem_replicate.mp hn).2.symm ▸ pageSize) ok
  simp only [List.sum_replicate_nat] at paid
  omega

end Supply
end M0.Runtime.Metadata.Borrow.Captured
