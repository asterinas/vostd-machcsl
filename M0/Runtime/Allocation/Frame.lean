import M0.Runtime.Allocation.Linear

/-! A footprint for a sequence of aligned writes. It carries ownership
bounds for all future accesses, plus value preservation outside the
written interval. The source and destination may each span several
regions as long as every individual access is covered. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 1600000

/-- Word writes cannot move, merge or reorder spans. The byte
contents are deliberately omitted so a later call can recover its
stack independently of all intervening stores. -/
def spanLayout (m : Memory) := m.map (fun s => (s.base,s.len))

structure Shape (m t : Memory) : Prop where
  has : ∀ {a n}, Has m a n → Has t a n
  whole : ∀ {a n}, Whole a n m → Whole a n t
  spans : spanLayout t = spanLayout m

structure Writes (m t : Memory) (a : PAddr) (n : Nat) : Prop extends Shape m t where
  keep : ∀ {q k v}, Word m q k v → apart a n q k → Word t q k v

variable {a d : PAddr} {n i : Nat} {m t u : Memory} {b : BootConfig}

theorem Shape.refl (m : Memory) : Shape m m := ⟨id,id,rfl⟩

theorem Shape.trans (h : Shape m t) (g : Shape t u) : Shape m u :=
  ⟨fun h' => g.has (h.has h'), fun h' => g.whole (h.whole h'),g.spans.trans h.spans⟩

theorem Shape.put (m : Memory) (a : PAddr) (n : Nat) (v : BitVec (8*n)) :
    Shape m (Allocation.put a n v m) :=
  ⟨fun h => h.put _ _ _, fun h => h.put _ _ _, by
    induction m with
    | nil => rfl
    | cons s m ih =>
      rw [Allocation.put]
      split
      · rfl
      exact congrArg (List.cons (s.base,s.len)) ih⟩

theorem Shape.returned (m : Memory) (pc newTail : PAddr) :
    Shape m (Allocation.returned m pc newTail) :=
  (((put _ _ _ _).trans (put _ _ _ _)).trans (put _ _ _ _)).trans (put _ _ _ _)

theorem Writes.refl (m : Memory) (a : PAddr) (n : Nat) : Writes m m a n :=
  ⟨.refl _, fun h _ => h⟩

theorem Writes.trans (h : Writes m t a n) (g : Writes t u a n) : Writes m u a n :=
  ⟨h.toShape.trans g.toShape, fun hv sep => g.keep (h.keep hv sep) sep⟩

theorem Writes.store (m : Memory) (a : PAddr) (n : Nat) (v : BitVec (8*n)) :
    Writes m (put a n v m) a n := ⟨.put _ _ _ _, fun h sep => other h sep _⟩

theorem Writes.widen {x : PAddr} {k : Nat} (h : Writes m t a n)
    (lo : x.toNat ≤ a.toNat) (hi : a.toNat + n ≤ x.toNat + k) : Writes m t x k := by
  refine ⟨h.toShape, fun hw sep => h.keep hw ?_⟩
  unfold apart at *
  omega

theorem Writes.fields {arena : Pools.Arena} {tail upper : PAddr} (w : Writes m t a n) {allowHigh : Bool} (p : Plan b allowHigh)
    (low : (table b).toNat ≤ a.toNat) (h : Fields arena m tail 0 upper) :
    Fields arena t tail 0 upper := by
  rw [p.table_eq] at low
  refine ⟨w.has h.stack, w.whole h.whole, w.keep h.flag ?_, w.keep h.active ?_,
    w.keep h.base ?_, w.keep h.limit ?_, w.keep h.second ?_, w.keep h.high ?_,
    w.keep h.cursor ?_, w.keep h.last ?_⟩
  all_goals exact Or.inr (Nat.le_trans (by decide +kernel) low)

theorem Writes.source {v : PAddr} (w : Writes m t a n) {allowHigh : Bool} (p : Plan b allowHigh)
    (low : (table b).toNat ≤ a.toNat) (hi : i < 512)
    (h : Word m (wordAt sourcePA i) 8 v) : Word t (wordAt sourcePA i) 8 v := by
  apply w.keep h
  rw [p.table_eq] at low
  refine Or.inr (Nat.le_trans ?_ low)
  rw [src_eq (Nat.le_of_lt hi)]
  have : sourcePA.toNat + 4096 ≤ Input.Tail.apPA.toNat := by decide +kernel
  omega

/-- Every original source word through the current copy cursor is now
present at its destination. This includes the padding following the
CPU-local data and the live allocator fields in the last part of the page. -/
structure Copied (m t : Memory) (d : PAddr) (i : Nat) : Prop extends Writes m t d 4096 where
  copied : ∀ j < i, ∀ v, Word m (wordAt sourcePA j) 8 v → Word t (wordAt d j) 8 v

theorem Copied.initial (m : Memory) (d : PAddr) : Copied m m d 0 :=
  ⟨.refl _ _ _, fun _ h => False.elim (by omega)⟩

theorem Copied.step (prev : Copied m t d i) (q : Page b d) (hi : i < 512)
    (h : Has m (wordAt d i) 8) {v : PAddr} (hv : Word m (wordAt sourcePA i) 8 v) :
    Copied m (put (wordAt d i) 8 v t) d (i+1) := by
  have eq := q.dstWord (Nat.le_of_lt hi)
  have w := Writes.store t (wordAt d i) 8 v
  refine ⟨prev.toWrites.trans (w.widen (by omega) (by omega)), ?_⟩
  intro j hj u hu
  by_cases sameIndex : j = i
  · subst j
    have sameValue : v = u := congrArg Prod.fst (Option.some.inj (hv.symm.trans hu))
    subst u
    exact same (prev.has h) v
  apply w.keep (prev.copied j (by omega) u hu)
  apply Or.inr
  rw [q.dstWord (by omega)]
  omega

end M0.Runtime.Allocation
