import M0.Runtime.Transport.View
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
  relocated : Word m (wordAt sourcePA apHartWord) 8 0xffffffff00000000
  mode : Word m (wordAt sourcePA flushWord) 8 8
  id : ∃ v : PAddr, Word m (wordAt sourcePA cpuWord) 8 v ∧ BitVec.extractLsb' (8 * cpuPart) 32 v = 0

structure Backing (b : BootConfig) (m : Memory) : Prop where
  src : Readable m sourcePA
  cells : ∀ j < b.harts - 1, Has m (slot b j) 8
  dest : ∀ j < b.harts - 1, Readable m (dst b j)
  sep : View.separated m

variable {b : BootConfig} {d a : PAddr} {m t : Memory} {i j n : Nat}

theorem Shape.separated (k : Shape m t) (sep : View.separated m) : View.separated t := by
  have eq := congrArg (List.map (fun x : PAddr × Nat => View.Interval.mk x.1.toNat x.2)) k.spans
  simp only [spanLayout, List.map_map] at eq
  change t.map View.area = m.map View.area at eq
  unfold View.separated
  rw [eq]
  exact sep

theorem Backing.keep (h : Backing b m) (k : Shape m t) : Backing b t :=
  ⟨k.readable h.src, fun _ e => k.has (h.cells _ e), fun _ e => k.readable (h.dest _ e),
    k.separated h.sep⟩

/-- Read the 32-bit field at any byte position inside a copied doubleword.
Disjoint spans rule out a shorter span shadowing only the field. -/
theorem field32 {v : PAddr} {p : PAddr} {off : Nat} (w : Word m a 8 v)
    (sep : View.separated m) (pos : p.toNat = a.toNat + off) (bound : off + 4 ≤ 8) :
    Word m p 4 (BitVec.extractLsb' (8 * off) 32 v) := by
  induction m with
  | nil => contradiction
  | cons s rest ih =>
    obtain ⟨away,tail⟩ := View.separated_cons.mp sep
    by_cases full : s.covers a 8 = true
    · have contains := full
      simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at contains
      have enough : s.covers p 4 = true := by
        simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq]
        omega
      apply (head_word enough).mpr
      rw [← (head_word full).mp w]
      have offset : s.offset p = s.offset a + off := by unfold Span.offset; omega
      unfold Span.read
      rw [offset]
      apply read_word
      intro j hj
      rw [Nat.add_assoc, ← nth_read s.bytes (s.offset a) 8 (off+j) (by omega)]
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [nthByte, BitVec.getLsbD_extractLsb', hk, decide_true,
        show 8*j+k < 32 by omega, Bool.true_and, Nat.mul_add, Nat.add_assoc]
    have old := (cons_word full).mp w
    have skip : s.covers p 4 ≠ true := by
      intro hit
      obtain ⟨q,hq,inc⟩ := View.required old
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
      have this := away t ht
      simp only [View.Interval.apart,View.Interval.inside,View.area,Span.covers,
        Bool.and_eq_true,decide_eq_true_eq] at this inc hit
      omega
    exact (cons_word skip).mpr (ih old tail)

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
  Word m (wordAt d apHartWord) 8 0xffffffff00000000 ∧ Word m (wordAt d flushWord) 8 8 ∧
  Word m (d + cpuOff) 4 0

theorem Template.copied (h : Template m) (w : Copied m t d 512)
    (q : Page b d) (sep : View.separated t) : Data t d := by
  obtain ⟨v,hv,hz⟩ := h.id
  have live := w.copied cpuWord (by decide +kernel) v hv
  have pos : (d + cpuOff).toNat = (wordAt d cpuWord).toNat + cpuPart := by
    have := q.top
    have off : cpuOff.toNat = 8 * cpuWord + cpuPart ∧ cpuOff.toNat < 4096 := by decide +kernel
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega),q.dstWord (by decide +kernel)]
    omega
  have current := field32 live sep pos (by decide +kernel)
  rw [hz] at current
  exact ⟨w.copied apHartWord (by decide +kernel) _ h.relocated, w.copied flushWord (by decide +kernel) _ h.mode, current⟩

theorem Page.interior (q : Page b d) (a : PAddr) (n : Nat)
    (bound : a.toNat + n ≤ 4096) :
    d.toNat ≤ (d+a).toNat ∧ (d+a).toNat + n ≤ d.toNat + 4096 := by
  have := q.top
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Data.keep (h : Data m d) (q : Page b d)
    (k : ∀ {a : PAddr} {n : Nat} {v : BitVec (8*n)}, d.toNat ≤ a.toNat →
      a.toNat + n ≤ d.toNat + 4096 → Word m a n v → Word t a n v) : Data t d := by
  have a := q.interior (BitVec.ofNat 64 (8 * apHartWord)) 8 (by decide +kernel)
  have c := q.interior (BitVec.ofNat 64 (8 * flushWord)) 8 (by decide +kernel)
  have e := q.interior cpuOff 4 (by decide +kernel)
  exact ⟨k a.1 a.2 h.1, k c.1 c.2 h.2.1, k e.1 e.2 h.2.2⟩

end M0.Runtime.Allocation
