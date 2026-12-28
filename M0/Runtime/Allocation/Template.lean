import M0.Runtime.Allocation.Pointer

/-! Only three words of the CPU-local source determine the AP report.
The remaining doublewords are copied from the current memory, including
the current allocator cursor. They need not be constant between calls. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def cpuOff := KA.currentCpu - KA.cpuLocal

structure Template (m : Memory) : Prop where
  relocated : Word m (wordAt sourcePA 131) 8 0xffffffff00000000
  mode : Word m (wordAt sourcePA 134) 8 8
  id : ∃ v : PAddr, Word m (wordAt sourcePA 183) 8 v ∧ BitVec.extractLsb' 0 32 v = 0

structure Backing (b : BootConfig) (m : Memory) : Prop where
  src : Readable m sourcePA
  cells : ∀ j < b.harts - 1, Has m (slot b j) 8
  dest : ∀ j < b.harts - 1, Readable m (dst b j)
  whole : ∀ j < b.harts - 1, Whole (dst b j + cpuOff) 8 m

variable {b : BootConfig} {d a : PAddr} {m t : Memory} {i j n : Nat}

theorem Backing.keep (h : Backing b m) (k : Shape m t) : Backing b t :=
  ⟨k.readable h.src, fun _ e => k.has (h.cells _ e), fun _ e => k.readable (h.dest _ e),
    fun _ e => k.whole (h.whole _ e)⟩

private theorem lowerWord (s : Span) (a : PAddr) :
    s.read a 4 = BitVec.extractLsb' 0 32 (s.read a 8) := by
  apply read_word
  intro j hj
  have hn := nth_read s.bytes (s.offset a) 8 j (by omega)
  rw [← hn]
  change nthByte (s.read a 8) j = _
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [nthByte, BitVec.getLsbD_extractLsb', Nat.zero_add, hk, decide_true,
    show 8*j+k < 32 by omega, Bool.true_and]

theorem low32 {v : PAddr} (w : Word m a 8 v) (whole : Whole a 8 m) :
    Word m a 4 (BitVec.extractLsb' 0 32 v) := by
  induction m with
  | nil => contradiction
  | cons s rest ih =>
    by_cases ok : s.covers a 1 = true
    · have full := whole _ List.mem_cons_self ok
      have enough : s.covers a 4 = true := by
        simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at full ⊢
        omega
      apply (head_word enough).mpr
      rw [lowerWord, (head_word full).mp w]
    have skip (n : Nat) (h : 1 ≤ n) : s.covers a n ≠ true := by
      intro hit
      apply ok
      simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at hit ⊢
      omega
    exact (cons_word (skip 4 (by decide))).mpr (ih ((cons_word (skip 8 (by decide))).mp w)
      (fun t ht => whole _ (List.mem_cons_of_mem _ ht)))

theorem Template.returned (h : Template m) (pc newTail : PAddr) :
    Template (Allocation.returned m pc newTail) := by
  obtain ⟨v,hv,hz⟩ := h.id
  refine ⟨?_,?_,v,?_,hz⟩
  all_goals
    refine other (other (other (other ?_ (by decide +kernel) _) (by decide +kernel) _)
      (by decide +kernel) _) (by decide +kernel) _
  · exact h.relocated
  · exact h.mode
  · exact hv

theorem Template.keep (h : Template m) {allowHigh : Bool} (p : Plan b allowHigh) (w : Writes m t a n)
    (low : (table b).toNat ≤ a.toNat) : Template t := by
  obtain ⟨v,hv,hz⟩ := h.id
  exact ⟨w.source p low (by decide) h.relocated, w.source p low (by decide) h.mode,
    v, w.source p low (by decide) hv, hz⟩

def Data (m : Memory) (d : PAddr) :=
  Word m (d + 0x418) 8 0xffffffff00000000 ∧ Word m (d + 0x430) 8 8 ∧
  Word m (d + cpuOff) 4 0

theorem Template.copied (h : Template m) (w : Copied m t d 512)
    (whole : Whole (d + cpuOff) 8 t) : Data t d := by
  obtain ⟨v,hv,hz⟩ := h.id
  have live : Word t (d + cpuOff) 8 v := w.copied 183 (by decide) v hv
  have current := low32 live whole
  rw [hz] at current
  exact ⟨w.copied 131 (by decide) _ h.relocated, w.copied 134 (by decide) _ h.mode, current⟩

theorem Page.interior (q : Page b d) (a : PAddr) (n : Nat)
    (bound : a.toNat + n ≤ 4096) :
    d.toNat ≤ (d+a).toNat ∧ (d+a).toNat + n ≤ d.toNat + 4096 := by
  have := q.top
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Data.keep (h : Data m d) (q : Page b d)
    (k : ∀ {a : PAddr} {n : Nat} {v : BitVec (8*n)}, d.toNat ≤ a.toNat →
      a.toNat + n ≤ d.toNat + 4096 → Word m a n v → Word t a n v) : Data t d := by
  have a := q.interior 0x418 8 (by decide)
  have c := q.interior 0x430 8 (by decide)
  have e := q.interior cpuOff 4 (by decide +kernel)
  exact ⟨k a.1 a.2 h.1, k c.1 c.2 h.2.1, k e.1 e.2 h.2.2⟩

end M0.Runtime.Allocation
