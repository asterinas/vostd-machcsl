import M0.Runtime.Allocation.Template

/-! Invariant after j APs have received their CPU-local page. It records
the next allocator cursor, the pointer and metadata of every completed
page, and the coverage needed for the remaining memory accesses. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def Published (b : BootConfig) (m : Memory) (j : Nat) :=
  Word m (slot b j) 8 (dst b j) ∧ Data m (dst b j)

structure Invariant (b : BootConfig) (j : Nat) (m : Memory) : Prop where
  bound : j ≤ b.harts - 1
  backing : Backing b m
  fields : Fields b m (dst b j)
  template : Template m
  done : ∀ i < j, Published b m i

variable {b : BootConfig} {m t : Memory} {i j : Nat} {a : PAddr}

theorem Plan.dstLow {allowHigh : Bool} (p : Plan b allowHigh) (hj : j ≤ b.harts - 1) :
    copiesStart b ≤ (dst b j).toNat := by
  rw [p.dst_eq hj]
  exact (p.copyBound hj).1

theorem Plan.slotLow {allowHigh : Bool} (p : Plan b allowHigh) (hj : j ≤ b.harts - 1) :
    (table b).toNat ≤ (slot b j).toNat := by
  rw [p.slot_eq hj]
  omega

private theorem above {n : Nat} {v : BitVec (8*n)} {allowHigh : Bool} (p : Plan b allowHigh) (low : (table b).toNat ≤ a.toNat)
    (w : Word m a n v) (pc newTail : PAddr) : Word (returned m pc newTail) a n v := by
  rw [p.table_eq] at low
  refine other (other (other (other w ?_ _) ?_ _) ?_ _) ?_ _
  all_goals exact Or.inl (Nat.le_trans (by decide +kernel) low)

private theorem retained {allowHigh : Bool} (p : Plan b allowHigh) (bound : metaStart b ≤ linearLimit)
    (more : j < b.harts - 1) (old : i < j)
    (pub : Published b m i)
    (w : Writes (returned m pageLink (dst b (j+1))) t (dst b j) 4096) :
    Published b (put (slot b j) 8 (dst b j) t) i := by
  have low := p.slotLow (Nat.le_of_lt (Nat.lt_trans old more))
  obtain ⟨slots, before, separate, _⟩ := p.separation old more
  have prior := above p low pub.1 pageLink (dst b (j+1))
  have slotend := p.slot_end (Nat.lt_trans old more)
  have page := p.page bound (Nat.lt_trans old more)
  refine ⟨other (w.keep prior (Or.inr (Nat.le_trans slotend (p.dstLow (Nat.le_of_lt more)))))
      (Or.inr slots) _, pub.2.keep page ?_⟩
  intro a n v lo hi hv
  have prev := above p (Nat.le_trans page.low lo) hv pageLink (dst b (j+1))
  exact other (w.keep prev (Or.inr (Nat.le_trans hi separate))) (Or.inl (Nat.le_trans before lo)) _

theorem Invariant.step (h : Invariant b j m) {allowHigh : Bool} (p : Plan b allowHigh)
    (bound : metaStart b ≤ linearLimit) (more : j < b.harts - 1)
    (w : Copied (returned m pageLink (dst b (j+1))) t (dst b j) 512) :
    Invariant b (j+1) (put (slot b j) 8 (dst b j) t) := by
  have page := p.page bound more
  have low := p.slotLow h.bound
  have alloc := Shape.returned m pageLink (dst b (j+1))
  have old := h.backing.keep (alloc.trans w.toShape)
  have source := h.template.returned pageLink (dst b (j+1))
  have fields := h.fields.returned pageLink (dst b (j+1))
  have store := Writes.store t (slot b j) 8 (dst b j)
  refine ⟨more, old.keep store.toShape, store.fields p low (w.fields p page.low fields),
    (source.keep p w.toWrites page.low).keep p store low, ?_⟩
  intro i hi
  by_cases eq : i = j
  · subst i
    have data := source.copied w (old.whole j more)
    refine ⟨same (old.cells j more) _, data.keep page ?_⟩
    intro a n v lo _ hv
    exact store.keep hv (Or.inl (Nat.le_trans (p.slot_end more) (Nat.le_trans (p.dstLow h.bound) lo)))
  exact retained p bound more (by omega) (h.done i (by omega)) w.toWrites

theorem Invariant.report (h : Invariant b (b.harts-1) m) :
    Report.Allocator b m ∧ ∀ k : Fin (b.harts - 1), Report.Copy b m k :=
  ⟨h.fields.report, fun k => h.done _ k.isLt⟩

end M0.Runtime.Allocation
