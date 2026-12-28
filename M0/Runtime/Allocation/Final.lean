import M0.Runtime.Allocation.Cpu

/-! The final Once publication and writes to CURRENT_CPU and NUM_CPUS
do not disturb any stored table slot, copied page or allocator field. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

def announced (b : BootConfig) (m : Memory) := if 1 < b.harts then publish b m else m
def finalMem (b : BootConfig) (m : Memory) := record b (announced b m)

variable {b : BootConfig} {m t : Memory} {a : PAddr} {n i : Nat} {v : BitVec (8*n)}

theorem announcedShape (b : BootConfig) (m : Memory) : Shape m (announced b m) := by
  unfold announced
  split
  · exact ((((Shape.put _ _ _ _).trans (.put _ _ _ _)).trans (.put _ _ _ _)).trans
      (.put _ _ _ _)).trans (.put _ _ _ _)
  exact .refl m

theorem finalKeep (b : BootConfig) (h : Word m a n v)
    (stack : apart framePA 80 a n) (once : apart storages 20 a n)
    (id : apart current 4 a n) (count : apart num 4 a n) :
    Word (finalMem b m) a n v := by
  unfold finalMem record
  refine other (other ?_ id _) count _
  unfold announced
  split
  · refine other (other (other (other (other h ?_ _) ?_ _) ?_ _) ?_ _) ?_ _
    all_goals
      have e : onceRA.toNat = framePA.toNat + 72 ∧
          flag.toNat = storages.toNat + 16 ∧ (storages+8).toNat = storages.toNat+8 := by decide +kernel
      unfold apart at *
      omega
  exact h

theorem finalHigh (b : BootConfig) (low : Input.Tail.apPA.toNat ≤ a.toNat)
    (h : Word m a n v) : Word (finalMem b m) a n v := by
  apply finalKeep b h
  all_goals exact Or.inl (Nat.le_trans (by decide +kernel) low)

theorem finalAllocator (h : Report.Allocator b m) : Report.Allocator b (finalMem b m) := by
  obtain ⟨u,v,w,x,y,z,c,e⟩ := h
  refine ⟨finalKeep b u ?_ ?_ ?_ ?_,finalKeep b v ?_ ?_ ?_ ?_,finalKeep b w ?_ ?_ ?_ ?_,
    finalKeep b x ?_ ?_ ?_ ?_,finalKeep b y ?_ ?_ ?_ ?_,finalKeep b z ?_ ?_ ?_ ?_,
    finalKeep b c ?_ ?_ ?_ ?_,finalKeep b e ?_ ?_ ?_ ?_⟩
  all_goals decide +kernel

theorem finalCopies (p : Plan b) (bound : metaStart b ≤ linearLimit)
    (empty : Empty m) (pages : ∀ i : Fin (b.harts-1), Copy b m i) :
    Copies b (finalMem b m) := by
  refine ⟨?_,?_,?_,fun i => ?_⟩
  · unfold finalMem record announced
    refine other (other ?_ (by decide +kernel) _) (by decide +kernel) _
    split
    · exact (empty.published b).1
    exact empty.base
  · unfold finalMem record announced
    refine other (other ?_ (by decide +kernel) _) (by decide +kernel) _
    split
    · exact (empty.published b).2.1
    rename_i one
    rw [show b.harts-1 = 0 by omega]
    exact empty.count
  · unfold finalMem record announced
    refine other (other ?_ (by decide +kernel) _) (by decide +kernel) _
    split
    · exact (empty.published b).2.2
    exact empty.zero
  have prior : Published b m i := pages i
  have low := p.slotLow (Nat.le_of_lt i.isLt)
  have page := p.page bound i.isLt
  have base := page.low
  rw [p.table_eq] at low base
  exact ⟨finalHigh b low prior.1,prior.2.keep page fun lo _ h =>
    finalHigh b (Nat.le_trans base lo) h⟩

theorem finalSnapshot (p : Plan b) (bound : metaStart b ≤ linearLimit)
    (hi : i < b.harts-1) (h : Snapshot b t m i) : Snapshot b t (finalMem b m) i := by
  have base := (p.page bound hi).low
  rw [p.table_eq] at base
  exact h.keep p bound hi fun lo _ hv => finalHigh b (Nat.le_trans base lo) hv

theorem finalCPU (b : BootConfig) (hc : Has m current 4) (hn : Has m num 4) :
    Word (finalMem b m) current 4 0 ∧ Word (finalMem b m) num 4 (harts b) := by
  have s := announcedShape b m
  exact ⟨other (same (s.has hc) _) (by decide +kernel) _,same ((s.has hn).put _ _ _) _⟩

end M0.Runtime.Allocation
