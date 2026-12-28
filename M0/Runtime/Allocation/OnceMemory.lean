import M0.Runtime.Allocation.Restore

/-! Mixed-width accesses to CPU_LOCAL_STORAGES. The Once lock is taken
by LR.W/SC.W and published by SB. Both refer to the same span. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def flag := storages + 16
def onceRA := KA.highPA (KernelInit.linked.second - 8)

structure Empty (m : Memory) : Prop where
  base : Word m storages 8 0
  count : Word m (storages+8) 8 0
  zero : Word m flag 4 0
  whole : Whole flag 4 m

variable {m t : Memory} {a : PAddr}

theorem Empty.keep {bytes : Nat} (h : Empty m) (w : Changes m t bytes)
    (bound : bytes ≤ 16 := by decide +kernel) : Empty t := by
  have sep : bump.toNat + 16 ≤ storages.toNat ∨ flag.toNat + 4 ≤ bump.toNat := by decide +kernel
  have endEq : flag.toNat = storages.toNat + 16 ∧ (storages+8).toNat = storages.toNat + 8 := by
    decide +kernel
  refine ⟨w.keep h.base ?_ ?_ ?_ ?_, w.keep h.count ?_ ?_ ?_ ?_,
    w.keep h.zero ?_ ?_ ?_ ?_, w.whole h.whole⟩
  all_goals first | (unfold apart; omega) | decide +kernel

theorem Empty.push (h : Empty m) (w : Writes m t framePA 80) : Empty t :=
  ⟨w.keep h.base (by decide +kernel),w.keep h.count (by decide +kernel),
    w.keep h.zero (by decide +kernel),w.whole h.whole⟩

theorem Empty.byte (h : Empty m) : Word m flag 1 0 := by
  have zero := h.zero
  have whole := h.whole
  clear h
  induction m with
  | nil => contradiction
  | cons s rest ih =>
    by_cases hit : s.covers flag 1 = true
    · have word := (head_word (whole s List.mem_cons_self hit)).mp zero
      apply (head_word hit).mpr
      apply read_word
      intro j hj
      have hv := nth_read s.bytes (s.offset flag) 4 j (by omega)
      change nthByte (s.read flag 4) j = _ at hv
      rw [word] at hv
      rw [← hv,show j = 0 by omega]
      decide +kernel
    have skip : s.covers flag 4 ≠ true := by
      intro full
      apply hit
      simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at full ⊢
      omega
    exact (cons_word hit).mpr (ih ((cons_word skip).mp zero)
      (fun s hs => whole _ (List.mem_cons_of_mem _ hs)))

private theorem two_low (s : Span) (a : PAddr) (h : s.read a 4 = 1) :
    (s.set a 1 (some 2)).read a 4 = 2 := by
  apply read_word
  intro j hj
  have old := nth_read s.bytes (s.offset a) 4 j hj
  change nthByte (s.read a 4) j = _ at old
  rw [h] at old
  change write s.bytes (s.offset a) 1 2 (s.offset a+j) = _
  rw [write]
  split
  · have ej : j = 0 := by omega
    subst j
    rw [Nat.add_sub_cancel_left]
    decide +kernel
  · rw [← old]
    have e : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases e with rfl | rfl | rfl <;> decide +kernel

theorem publishFlag (entire : Whole a 4 m) (old : Word m a 4 1) :
    Word (put a 1 2 m) a 4 2 := by
  induction m with
  | nil => contradiction
  | cons s rest ih =>
    rw [put]
    split
    · rename_i hit
      have h := entire _ List.mem_cons_self hit
      exact (head_word (s := s.set a 1 (some 2)) h).mpr (two_low s a ((head_word h).mp old))
    · rename_i miss
      have skip : s.covers a 4 ≠ true := by
        intro full
        apply miss
        simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at full ⊢
        omega
      exact (cons_word skip).mpr (ih (fun t ht => entire t (List.mem_cons_of_mem _ ht))
        ((cons_word skip).mp old))

def claim (m : Memory) := put flag 4 1 (put onceRA 8 resume m)
def data (b : BootConfig) (m : Memory) :=
  put (storages + 8) 8 (apCount b) (put storages 8 (direct (table b)) (claim m))
def publish (b : BootConfig) (m : Memory) := put flag 1 2 (data b m)

theorem Empty.busy (h : Empty m) (b : BootConfig) :
    Word (data b m) flag 4 1 ∧ Whole flag 4 (data b m) := by
  refine ⟨other (other (same ((show Has m flag 4 from ⟨_,h.zero⟩).put _ _ _) _) ?_ _) ?_ _,
    (((h.whole.put _ _ _).put _ _ _).put _ _ _).put _ _ _⟩
  all_goals decide +kernel

theorem Empty.published (h : Empty m) (b : BootConfig) :
    Word (publish b m) storages 8 (direct (table b)) ∧
    Word (publish b m) (storages+8) 8 (apCount b) ∧ Word (publish b m) flag 4 2 := by
  have base : Has m storages 8 := ⟨_,h.base⟩
  have count : Has m (storages+8) 8 := ⟨_,h.count⟩
  refine ⟨other (other (same ((base.put _ _ _).put _ _ _) _) ?_ _) ?_ _,
    other (same (((count.put _ _ _).put _ _ _).put _ _ _) _) ?_ _,
    publishFlag (h.busy b).2 (h.busy b).1⟩
  all_goals decide +kernel

theorem savedLink (h : Has m onceRA 8) (b : BootConfig) : Word (publish b m) onceRA 8 resume := by
  refine other (other (other (other (same h resume) ?_ _) ?_ _) ?_ _) ?_ _
  all_goals decide +kernel

end M0.Runtime.Allocation
