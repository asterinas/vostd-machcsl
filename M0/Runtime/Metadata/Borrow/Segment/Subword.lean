import M0.Runtime.Allocation.Memory
import MachCSL.UByteFrame

/-! Relate a stored word to subsequent narrower loads. A memory list
alone might have a shorter span shadowing the word. Its separation
ownership rules this out at the byte being read. -/
namespace M0.Runtime.Metadata.Borrow.Segment
open MachCSL M0.Early Allocation
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 950000

/-- Narrowing to a shorter access at the same address always preserves
availability. A specific value additionally requires the disjointness
argument used by `subword` below. -/
theorem narrow {m : Memory} {p : PAddr} {n k : Nat} (h : Has m p n) (le : k ≤ n) :
    Has m p k := by
  induction m with
  | nil => obtain ⟨_,h⟩ := h; contradiction
  | cons s m ih =>
    by_cases hit : s.covers p k = true
    · exact ⟨_,(head_word hit).mpr rfl⟩
    have miss : s.covers p n ≠ true := by
      intro big
      apply hit
      simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at big ⊢
      omega
    obtain ⟨_,w⟩ := h
    obtain ⟨_,small⟩ := ih ⟨_,(cons_word miss).mp w⟩
    exact ⟨_,(cons_word hit).mpr small⟩

private theorem byteAt {s : Span} {a p : PAddr} {n i : Nat}
    (hit : s.covers a n = true) (pos : p.toNat = a.toNat + i) (inside : i < n) :
    s.covers p 1 = true ∧ s.read p 1 = nthByte (s.read a n) i := by
  simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at hit ⊢
  refine ⟨by omega,?_⟩
  have offset : s.offset p = s.offset a + i := by unfold Span.offset; omega
  rw [Span.read,Span.read,nth_read _ _ _ _ inside,offset]
  simp [Early.read]

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private theorem exclusive (p : PAddr) (x y : BitVec 8) :
    bytesPointsTo p 1 (DFrac.own 1) x ∗ bytesPointsTo p 1 (DFrac.own 1) y ⊢@{IProp GF}
      ⌜False⌝ := by
  unfold bytesPointsTo ctxBytes
  rw [show List.range 1 = [0] by rfl]
  refine .trans (sep_mono BigSepL.bigSepL_cons.1 BigSepL.bigSepL_cons.1) ?_
  iintro ⟨⟨Hx,_⟩,⟨Hy,_⟩⟩
  ihave %ne := ub_ctxByte_ne curCtx _ _ _ _ $$ [Hx Hy]
  · iframe Hx Hy
  ipureintro
  exact ne rfl

theorem subword {m : Memory} {a p : PAddr} {n i : Nat} {x : BitVec (8*n)}
    (word : Word m a n x) (pos : p.toNat = a.toNat + i) (inside : i < n) :
    owns (GF := GF) m ⊢ ⌜Word m p 1 (nthByte x i)⌝ := by
  induction m with
  | nil => contradiction
  | cons s m ih =>
    by_cases hit : s.covers a n = true
    · have sub := byteAt hit pos inside
      iintro _
      ipureintro
      rw [← (head_word hit).mp word]
      exact (head_word sub.1).mpr sub.2
    have old := (cons_word hit).mp word
    rw [owns]
    iintro ⟨Hs,Hm⟩
    ihave %sub := ih old $$ Hm
    by_cases shadow : s.covers p 1 = true
    · icases s.access p 1 none shadow $$ Hs with ⟨Hx,_⟩
      icases sub.borrow $$ Hm with ⟨Hy,_⟩
      ihave %bad := exclusive p _ _ $$ [Hx Hy]
      · iframe Hx Hy
      contradiction
    ipureintro
    exact (cons_word shadow).mpr sub

private theorem unique {m : Memory} {s : Span} {a : PAddr} (hit : s.covers a 1 = true) :
    s.own ∗ owns m ⊢@{IProp GF} ⌜∀ t ∈ m, t.covers a 1 ≠ true⌝ := by
  induction m with
  | nil => iintro _; ipureintro; simp
  | cons t m ih =>
    rw [owns]
    iintro ⟨Hs,Ht,Hm⟩
    by_cases overlap : t.covers a 1 = true
    · icases s.access a 1 none hit $$ Hs with ⟨Hx,_⟩
      icases t.access a 1 none overlap $$ Ht with ⟨Hy,_⟩
      ihave %bad := exclusive a _ _ $$ [Hx Hy]
      · iframe Hx Hy
      contradiction
    ihave %other := ih $$ [Hs Hm]
    · iframe Hs Hm
    ipureintro
    exact List.forall_mem_cons.mpr ⟨overlap,other⟩

/-- Every byte of a live word refers to the same span as the full
word. In particular an SB to a lock byte at a nonzero offset cannot
hit a shorter span that would shadow the following AMO. -/
theorem wholeAt {m : Memory} {a p : PAddr} {n i : Nat} {x : BitVec (8*n)}
    (word : Word m a n x) (pos : p.toNat = a.toNat + i) (size : i < n) :
    owns (GF := GF) m ⊢ ⌜∀ s ∈ m, s.covers p 1 = true → s.covers a n = true⌝ := by
  induction m with
  | nil => contradiction
  | cons s m ih =>
    rw [owns]
    iintro ⟨Hs,Hm⟩
    by_cases hit : s.covers a n = true
    · have lead := (byteAt hit pos size).1
      ihave %other := unique lead $$ [Hs Hm]
      · iframe Hs Hm
      ipureintro
      exact List.forall_mem_cons.mpr
        ⟨fun _ => hit, fun t ht shadow => False.elim (other t ht shadow)⟩
    have old := (cons_word hit).mp word
    by_cases shadow : s.covers p 1 = true
    · ihave %sub := subword old pos size $$ Hm
      icases s.access p 1 none shadow $$ Hs with ⟨Hx,_⟩
      icases sub.borrow $$ Hm with ⟨Hy,_⟩
      ihave %bad := exclusive p _ _ $$ [Hx Hy]
      · iframe Hx Hy
      contradiction
    ihave %rest := ih old $$ Hm
    ipureintro
    exact List.forall_mem_cons.mpr ⟨fun bad => False.elim (shadow bad),rest⟩

theorem whole {m : Memory} {a : PAddr} {n : Nat} {x : BitVec (8*n)}
    (word : Word m a n x) (size : 0 < n) :
    owns (GF := GF) m ⊢ ⌜Whole a n m⌝ :=
  wholeAt (p := a) (i := 0) word rfl size

end M0.Runtime.Metadata.Borrow.Segment
