import M0.Runtime.Transport.Memory
import M0.Runtime.Allocation.Memory

/-! The same bytes may be owned using different spans. A computation on
separated subranges lifts to a larger memory when every subrange is
contained in a single span of the larger memory. In particular a read
straddling two distinct spans cannot justify a larger load. -/
namespace M0.Runtime.View
open MachCSL LeanRV64D M0.Early

set_option maxHeartbeats 1800000

structure Interval where
  start : Nat
  len : Nat
  deriving DecidableEq

def Interval.apart (p q : Interval) :=
  p.start + p.len ≤ q.start ∨ q.start + q.len ≤ p.start

instance (p q : Interval) : Decidable (p.apart q) := by unfold Interval.apart; infer_instance

def Interval.inside (p q : Interval) :=
  q.start ≤ p.start ∧ p.start + p.len ≤ q.start + q.len

theorem Interval.trans {p q r : Interval} (h : p.inside q) (k : q.inside r) :
    p.inside r := ⟨Nat.le_trans k.1 h.1, Nat.le_trans h.2 k.2⟩

def area (s : Span) : Interval := ⟨s.base.toNat,s.len⟩

def separated (m : Memory) := (m.map area).Pairwise Interval.apart

instance (m : Memory) : Decidable (separated m) := by unfold separated; infer_instance

def spanFits (s : Span) (f : Bytes) := ∀ j < s.len, s.bytes j = f (s.base.toNat + j)
def fits (m : Memory) (f : Bytes) := ∀ s ∈ m, spanFits s f

variable {m t : Memory} {s : Span} {f : Bytes} {a : PAddr} {n : Nat}

theorem separated_cons : separated (s :: m) ↔
    (∀ d ∈ m, (area s).apart (area d)) ∧ separated m := by
  simp [separated,List.pairwise_cons]

theorem fits_cons : fits (s :: m) f ↔ spanFits s f ∧ fits m f := by simp [fits]

theorem fits_append : fits (m ++ t) f ↔ fits m f ∧ fits t f := by
  simp [fits,or_imp,forall_and]

theorem inside_iff : (Interval.mk a.toNat n).inside (area s) ↔ s.covers a n = true := by
  simp [Span.covers, Interval.inside, area]

def update (f : Bytes) (a : PAddr) (n : Nat) (v : Option (BitVec (8*n))) : Bytes :=
  match v with
  | none => f
  | some w => write f a.toNat n w

theorem unchanged (hs : spanFits s f) (sep : (area s).apart ⟨a.toNat,n⟩)
    (v : Option (BitVec (8*n))) : spanFits s (update f a n v) := by
  cases v with
  | none => exact hs
  | some w =>
    intro j hj
    simp only [Interval.apart, area] at sep
    rw [hs j hj, update, write, ite_eq_right (by omega)]

theorem assign (hs : spanFits s f) (h : s.covers a n = true)
    (v : Option (BitVec (8*n))) : spanFits (s.set a n v) (update f a n v) := by
  cases v with
  | none => exact hs
  | some w =>
    intro j hj
    simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Span.set, Span.offset, update, write] at hj ⊢
    have he : a.toNat - s.base.toNat ≤ j ∧ j < a.toNat - s.base.toNat + n ↔
        a.toNat ≤ s.base.toNat + j ∧ s.base.toNat + j < a.toNat + n := by omega
    simp only [he, hs j hj, show j - (a.toNat - s.base.toNat) =
        s.base.toNat + j - a.toNat by omega]
    congr 1

theorem load (hs : spanFits s f) (h : s.covers a n = true) :
    s.read a n = read f a.toNat n := by
  simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at h
  apply Allocation.read_word
  intro j hj
  rw [nth_read _ _ _ _ hj, hs _ (by unfold Span.offset; omega)]
  exact congrArg f (by unfold Span.offset; omega)

def available (m : Memory) (p : Interval) := ∃ q ∈ m.map area, p.inside q

theorem available_cons {p : Interval} :
    available (s :: m) p ↔ p.inside (area s) ∨ available m p := by
  simp only [available, List.map_cons, List.mem_cons]
  constructor
  · rintro ⟨q,rfl|h,hq⟩
    · exact Or.inl hq
    exact Or.inr ⟨q,h,hq⟩
  · rintro (h|⟨q,h,hq⟩)
    · exact ⟨_,Or.inl rfl,h⟩
    exact ⟨q,Or.inr h,hq⟩

theorem required {m' : Memory} {v : Option (BitVec (8*n))} {w : BitVec (8*n)}
    (h : Early.access a n v m = some (w,m')) : available m ⟨a.toNat,n⟩ := by
  induction m generalizing m' with
  | nil => contradiction
  | cons s m ih =>
    rw [Early.access] at h
    split at h
    · exact available_cons.mpr (Or.inl (inside_iff.mpr (by assumption)))
    obtain ⟨⟨_,_⟩,eq,he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact available_cons.mpr (Or.inr (ih eq))

theorem realize (hm : separated m) (hf : fits m f) (ha : available m ⟨a.toNat,n⟩)
    (v : Option (BitVec (8*n))) :
    ∃ m', Early.access a n v m = some (read f a.toNat n,m') ∧
      m'.map area = m.map area ∧ fits m' (update f a n v) := by
  induction m with
  | nil => simp [available] at ha
  | cons s m ih =>
    obtain ⟨apart,ht⟩ := separated_cons.mp hm
    obtain ⟨hs,hr⟩ := fits_cons.mp hf
    rw [Early.access]
    split
    · rename_i hit
      rw [load hs hit]
      refine ⟨_,rfl,?_,fits_cons.mpr ⟨assign hs hit v,?_⟩⟩
      · cases v <;> rfl
      intro d hd
      apply unchanged (hr d hd)
      have sep := apart d hd
      simp only [Interval.apart, area] at sep ⊢
      simp only [Span.covers, Bool.and_eq_true, decide_eq_true_eq] at hit
      omega
    rename_i no
    have rest := (available_cons.mp ha).resolve_left (fun h => no (inside_iff.mp h))
    obtain ⟨m',out,eq,ok⟩ := ih ht hr rest
    rw [out]
    refine ⟨s::m',rfl, by simp only [List.map_cons,eq], fits_cons.mpr ⟨unchanged hs ?_ v,ok⟩⟩
    obtain ⟨p,hp,inside⟩ := rest
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
    have sep := apart d hd
    simp only [Interval.apart, Interval.inside, area] at sep inside ⊢
    omega

/-- Physical view inclusion. Only the addresses of successful accesses
must have backing storage in the richer memory. -/
def includes (m t : Memory) := ∀ p ∈ m.map area, available t p

def relation (m t : Memory) := separated m ∧ separated t ∧ includes m t ∧
    ∃ f, fits m f ∧ fits t f

def simulation : Simulation where
  rel := relation
  access := by
    rintro m m' t a n v w ⟨sm,st,inc,f,fm,ft⟩ h
    have hm := required h
    obtain ⟨_,hm',dom,real⟩ := realize sm fm hm v
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans hm'))
    obtain ⟨p,hp,sub⟩ := hm
    obtain ⟨q,hq,sub'⟩ := inc p hp
    obtain ⟨t',ht',dom',real'⟩ := realize st ft
      (a := a) (n := n) ⟨q,hq,Interval.trans sub sub'⟩ v
    refine ⟨t',ht',?_,?_,?_,_,real,real'⟩
    · unfold separated; rwa [dom]
    · unfold separated; rwa [dom']
    · unfold includes available; rw [dom,dom']; exact inc

end M0.Runtime.View
