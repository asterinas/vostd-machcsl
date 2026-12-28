import M0.Runtime.Allocation.Invariant

/-! Record the source page as observed by each memcpy. The source range
includes live allocator data, so different copies need not have identical
padding. Words outside the allocator's writes retain their original values. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

/-- Outside the AP arena only the allocator's return slot, lock and bump
pointer(s) can be modified by a table or page allocation. A high-pool
fallback uses the adjacent doubleword too, widening cursorBytes to 16. -/
structure Changes (m t : Memory) (cursorBytes : Nat := 8) : Prop extends Shape m t where
  keep : ∀ {a n v}, Word m a n v → a.toNat + n ≤ Input.Tail.apPA.toNat →
    apart savedPC 8 a n → apart alloc 4 a n → apart bump cursorBytes a n → Word t a n v

/-- All 512 doublewords of page i agree with an intermediate source
whose allocator cursor has just advanced past this page. -/
def Snapshot (b : BootConfig) (initial result : Memory) (i : Nat) :=
  ∃ src, Changes initial src ∧ Fields b src (dst b (i+1)) ∧
    ∀ k < 512, ∃ v : PAddr, Word src (wordAt sourcePA k) 8 v ∧
      Word result (wordAt (dst b i) k) 8 v

structure History (b : BootConfig) (m t : Memory) (j : Nat) : Prop extends Changes m t where
  pages : ∀ i < j, Snapshot b m t i

variable {b : BootConfig} {m t u : Memory} {i j : Nat} {a : PAddr} {n : Nat}

theorem Changes.refl (m : Memory) (bytes : Nat := 8) : Changes m m bytes :=
  ⟨.refl _,fun hv _ _ _ _ => hv⟩

theorem Changes.trans {bytes : Nat} (h : Changes m t bytes) (g : Changes t u bytes) :
    Changes m u bytes :=
  ⟨h.toShape.trans g.toShape,fun hv hi a c d => g.keep (h.keep hv hi a c d) hi a c d⟩

theorem Changes.returned (m : Memory) (pc tail : PAddr) :
    Changes m (returned m pc tail) := by
  refine ⟨.returned _ _ _, fun {q k v} hv _ st flag cur => ?_⟩
  refine other (other (other (other hv st _) flag _) cur _) ?_ _
  unfold apart at flag ⊢
  omega

theorem Changes.arena {bytes : Nat} {allowHigh : Bool} (p : Plan b allowHigh) (low : (table b).toNat ≤ a.toNat)
    (w : Writes m t a n) : Changes m t bytes := by
  rw [p.table_eq] at low
  exact ⟨w.toShape,fun hv hi _ _ _ => w.keep hv (Or.inr (Nat.le_trans hi low))⟩

theorem Snapshot.keep (h : Snapshot b m t i) (p : Plan b)
    (limit : metaStart b ≤ linearLimit) (more : i < b.harts-1)
    (k : ∀ {a : PAddr} {v : PAddr}, (dst b i).toNat ≤ a.toNat →
      a.toNat + 8 ≤ (dst b i).toNat + 4096 → Word t a 8 v → Word u a 8 v) :
    Snapshot b m u i := by
  obtain ⟨s, delta, f, hs⟩ := h
  refine ⟨s,delta,f,fun n hn => ?_⟩
  obtain ⟨v, src, dst⟩ := hs n hn
  have eq := (p.page limit more).dstWord (Nat.le_of_lt hn)
  exact ⟨v,src,k (by omega) (by omega) dst⟩

theorem Snapshot.original (h : Snapshot b m t i) {k : Nat} (hk : k < 512)
    {v : PAddr} (hv : Word m (wordAt sourcePA k) 8 v)
    (lock : apart alloc 4 (wordAt sourcePA k) 8)
    (cursor : apart bump 8 (wordAt sourcePA k) 8) :
    Word t (wordAt (dst b i) k) 8 v := by
  obtain ⟨s, delta, _, hs⟩ := h
  obtain ⟨w,src,atDst⟩ := hs k hk
  have eq := src_eq (Nat.le_of_lt hk)
  have top : sourcePA.toNat + 4096 ≤ Input.Tail.apPA.toNat := by decide +kernel
  have bot : savedPC.toNat + 8 ≤ sourcePA.toNat := by decide +kernel
  have same := delta.keep hv (by omega) (Or.inl (by omega)) lock cursor
  have e : w = v := congrArg Prod.fst (Option.some.inj (src.symm.trans same))
  rw [← e]
  exact atDst

theorem History.step (p : Plan b) (limit : metaStart b ≤ linearLimit)
    (more : j < b.harts-1) (inv : Invariant b j t) (h : History b m t j)
    (w : Copied (returned t pageLink (dst b (j+1))) u (dst b j) 512) :
    History b m (put (slot b j) 8 (dst b j) u) (j+1) := by
  have inc := Changes.returned t pageLink (dst b (j+1))
  have slotW := Writes.store u (slot b j) 8 (dst b j)
  have page := p.page limit more
  have priorChanges := h.toChanges.trans inc
  refine ⟨(priorChanges.trans (.arena p page.low w.toWrites)).trans
    (.arena p (p.slotLow inv.bound) slotW), ?_⟩
  intro i hi
  by_cases eq : i = j
  · subst i
    refine ⟨_, priorChanges, inv.fields.returned _ _, fun k hk => ?_⟩
    obtain ⟨v,src⟩ := inc.has (inv.backing.src k hk)
    have sum := page.dstWord (Nat.le_of_lt hk)
    have sep := Nat.le_trans (p.slot_end more) (p.dstLow inv.bound)
    exact ⟨v,src,slotW.keep (w.copied k hk v src) (Or.inl (by omega))⟩
  have prior : i < j := by omega
  obtain ⟨_,low,high,_⟩ := p.separation prior more
  have bot := (p.page limit (Nat.lt_trans prior more)).low
  rw [p.table_eq] at bot
  refine (h.pages i prior).keep p limit (Nat.lt_trans prior more) ?_
  intro a v lo hi hv
  have h0 := Nat.le_trans bot lo
  refine slotW.keep (w.keep ?_ (Or.inr (Nat.le_trans hi high))) (Or.inl (Nat.le_trans low lo))
  refine other (other (other (other hv ?_ _) ?_ _) ?_ _) ?_ _
  all_goals exact Or.inl (Nat.le_trans (by decide +kernel) h0)

end M0.Runtime.Allocation
