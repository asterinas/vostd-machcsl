import M0.Runtime.Geometry.Pipeline.Spec

/-! The serialized input determines both the usable bytes and the
allocator's choice. A successful request cannot include a byte of any
higher-priority reservation in the original, possibly overlapping list. -/

namespace M0.Runtime.Geometry.Pipeline
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions.Normalize
open M0.Runtime.Geometry.Normalize M0.FrameMeta

set_option maxHeartbeats 460000
set_option maxRecDepth 65536

variable {rs : List Region} {top : Nat} {bank : RamBank}

theorem sourceEncoding (fits : rs.length ≤ 512) (xs : Bytes) : encodes (source rs xs) rs := by
  have zero : encodes (Normalize.count xs 0) [] := by
    constructor
    · exact readBack xs 0x3000 8 (word 0)
    · intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
  simpa only [List.length_nil,List.nil_append,source] using
    emitAll_encodes zero rs (by simpa using fits)

namespace Input
variable (h : Input rs top)
include h

theorem rows (xs : Bytes) : Search.Rows (source rs xs) 0 rs :=
  (Compact.encoded_iff.mp (sourceEncoding h.count xs)).2

theorem correct : Search.Correct rs top (Search.result rs top) :=
  Search.result_correct h.fits h.positive h.endpt h.aligned

theorem table : Extrema.Table (Search.result rs top) :=
  Extrema.ofPartition h.correct.partition (Search.cut_fits h.fits h.endpt)

theorem nonempty : Search.result rs top ≠ [] := by
  obtain ⟨_,m,_⟩ := h.correct.partition.covers 0 (Nat.le_refl _) h.positive
  exact List.ne_nil_of_mem m

theorem capacity : (Search.result rs top).length ≤ 512 := by
  have size := (Search.sweep (h.rows (fun _ => 0)) h.count h.fits h.positive h.endpt h.room).2
  refine Nat.le_trans h.correct.length ?_
  rwa [Search.emitted,List.length_map]

theorem usable (x : Nat) :
    Extrema.usable (Search.result rs top) x ↔ x < top ∧ Available rs x := by
  constructor
  · rintro ⟨a,m,tag,hit⟩
    have bound := Nat.lt_of_lt_of_le hit.2 (h.correct.partition.bounds.2 a m).2
    have lo := h.correct.lowest a m x hit
    rw [tag] at lo
    refine ⟨bound,?_,lo.least⟩
    rcases lo.source with ⟨b,hb,atB,t⟩ | ⟨bad,_⟩
    · exact ⟨b,hb,t,atB⟩
    exact absurd bad (by decide)
  · rintro ⟨bound,⟨b,hb,t,atB⟩,least⟩
    obtain ⟨a,m,hit⟩ := h.correct.partition.covers x (Nat.zero_le _) bound
    have lo := h.correct.lowest a m x hit
    refine ⟨a,m,?_,hit⟩
    have hi := lo.least b hb atB
    rw [t] at hi
    rcases lo.source with ⟨c,hc,atC,tag⟩ | ⟨_,empty⟩
    · have lower := least c hc atC
      rw [tag] at lower
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lower)
    exact absurd atB (empty b hb)

/-- Adjacent input rows can be merged. Use both endpoints of the
resulting interval to prove containment in the physical bank. -/
theorem backed (mem : Backing rs top bank) : Selection.Backed (Search.result rs top) bank := by
  refine ⟨h.table,?_,?_⟩
  · intro a m tag
    have bound (x : Nat) (hit : a.contains x) : bank.base ≤ x ∧ x < bank.limit := by
      obtain ⟨_,⟨b,hb,t,atB⟩,_⟩ := (h.usable x).mp ⟨a,m,tag,hit⟩
      obtain ⟨lo,hi⟩ := mem.inside b hb t
      exact ⟨Nat.le_trans lo atB.1,Nat.lt_of_lt_of_le atB.2 hi⟩
    have pos : a.start.toNat < a.stop := (Selection.soundRows h.table a m).1
    have lo := (bound a.start.toNat ⟨Nat.le_refl _,pos⟩).1
    have hi := (bound (a.stop - 1) ⟨by omega,by omega⟩).2
    exact ⟨lo,by omega⟩
  obtain ⟨x,hx,lo,ok⟩ := mem.low
  obtain ⟨a,m,tag,atA⟩ := (h.usable x).mpr ⟨hx,ok⟩
  exact ⟨a,m,tag,Nat.lt_of_le_of_lt atA.1 lo⟩

theorem requests (mem : Backing rs top bank) (ns : List Nat)
    (pages : ∀ n ∈ ns, Pools.Cursors.Pages n) :
    Pools.Cursors.Chain bank (Selection.freeRows (Search.result rs top)) (events rs top ns) ∧
    (events rs top ns).Pairwise (fun a b => ∀ x, a.covers x → ¬ b.covers x) ∧
    ∀ a ∈ events rs top ns, ∀ x, a.covers x → x < top ∧ Available rs x := by
  obtain ⟨chain,pair,_⟩ := (h.backed mem).requests ns pages
  exact ⟨chain,pair,fun _ m x hit => (h.usable x).mp (chain.origin m hit)⟩

end Input
end M0.Runtime.Geometry.Pipeline
