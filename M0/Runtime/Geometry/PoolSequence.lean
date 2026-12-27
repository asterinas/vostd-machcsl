import M0.Runtime.Pools.Cursors
import M0.Runtime.Geometry.HighPool

/-! Page-aligned allocation sequences from both boot pools. The result
records a success or failure for each request, so failures can be followed
by smaller requests. Physical ownership is split only for successes. -/

namespace M0.Runtime.Pools
open MachCSL M0.Allocator M0.Regions.Normalize Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

namespace Cursors

structure Event where
  address : Option PAddr
  size : Nat

def Event.bytes (e : Event) : Nat := if e.address.isSome then e.size else 0

def Event.covers (e : Event) (p : Nat) : Prop :=
  ∃ a, e.address = some a ∧ a.toNat ≤ p ∧ p < a.toNat + e.size

def Event.take (e : Event) (r : FreeRAM) : FreeRAM :=
  match e.address with
  | none => r
  | some a => r.takeRange a e.size

def run (s : Cursors) : List Nat → List Event × Cursors
  | [] => ([],s)
  | n :: ns =>
    let (a,t) := s.step n
    let (es,u) := t.run ns
    (⟨a,n⟩ :: es,u)

def residual (r : FreeRAM) : List Event → FreeRAM
  | [] => r
  | e :: es => residual (e.take r) es

def Pages (n : Nat) : Prop := 0 < n ∧ n % 4096 = 0

/-- A missing high pool is encoded by the sentinel 0..0. In particular
it does not require a physical bank beginning at address zero. -/
structure Valid (s : Cursors) (r : FreeRAM) (bank : RamBank) : Prop where
  low : Cursor.Valid r s.low bank
  high : (s.high.tail = 0 ∧ s.high.limit = 0) ∨
    (s.low.limit.toNat ≤ s.high.tail.toNat ∧ Cursor.Valid r s.high bank)

/-- Every successful byte came from the free pool at that step. -/
structure Receipt (bank : RamBank) (r : FreeRAM) (e : Event) : Prop where
  pages : Pages e.size
  reserved : ∀ a, e.address = some a →
    bank.contains a e.size ∧ a.toNat % 4096 = 0 ∧ available r.free a e.size

inductive Chain (bank : RamBank) : FreeRAM → List Event → Prop
  | nil {r} : Chain bank r []
  | cons {r e es} : Receipt bank r e → Chain bank (e.take r) es → Chain bank r (e :: es)

/-- No cursor moves backwards or wraps. There is no loss of space to
padding because every request and both cursors are page-aligned. -/
structure Progress (s t : Cursors) (n : Nat) : Prop where
  lowEnd : t.low.limit = s.low.limit
  highEnd : t.high.limit = s.high.limit
  low : s.low.tail.toNat ≤ t.low.tail.toNat
  high : s.high.tail.toNat ≤ t.high.tail.toNat
  total : t.low.tail.toNat + t.high.tail.toNat =
    s.low.tail.toNat + s.high.tail.toNat + n

variable {s t u : Cursors} {n k : Nat} {bank : RamBank} {r : FreeRAM}

theorem Progress.refl (s : Cursors) : Progress s s 0 :=
  ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _,rfl⟩

theorem Progress.trans (h : Progress s t n) (k' : Progress t u k) : Progress s u (n+k) :=
  ⟨k'.lowEnd.trans h.lowEnd,k'.highEnd.trans h.highEnd,Nat.le_trans h.low k'.low,
    Nat.le_trans h.high k'.high,by rw [k'.total,h.total,Nat.add_assoc]⟩

private theorem stable {c : Cursor} {a : PAddr} (v : Cursor.Valid r c bank)
    (apart : a.toNat + n ≤ c.tail.toNat ∨ c.limit.toNat ≤ a.toNat) :
    Cursor.Valid (r.takeRange a n) c bank := by
  refine { v with free := ?_ }
  exact fun p lo hi => ⟨v.free p lo hi,by omega⟩

private theorem issued {c : Cursor} (v : Cursor.Valid r c bank) (fits : c.Fits c.tail n) :
    Receipt bank r ⟨some c.tail,n⟩ := by
  refine ⟨⟨fits.2.2.1,fits.2.2.2.1⟩,?_⟩
  rintro a h
  cases h
  exact ⟨v.inside fits,fits.2.1,v.available fits⟩

theorem Valid.step (v : Valid s r bank) (size : Pages n) :
    let e := Event.mk (s.step n).1 n
    Receipt bank r e ∧ Valid (s.step n).2 (e.take r) bank ∧ Progress s (s.step n).2 e.bytes := by
  by_cases l : s.low.tail.toNat + n ≤ s.low.limit.toNat
  · rw [stepLow l]
    have ok : s.low.Fits s.low.tail n := ⟨Nat.le_refl _,v.low.aligned,size.1,size.2,l⟩
    have eq := ok.noWrap
    refine ⟨issued v.low ok,⟨v.low.advance ok,?_⟩,
      ⟨rfl,rfl,?_,Nat.le_refl _,?_⟩⟩
    · rcases v.high with empty | ⟨sep,hi⟩
      · exact Or.inl empty
      exact Or.inr ⟨sep,stable hi (Or.inl (Nat.le_trans l sep))⟩
    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq eq.symm)
    · change (s.low.advance s.low.tail n).tail.toNat + s.high.tail.toNat =
        s.low.tail.toNat + s.high.tail.toNat + n
      omega
  by_cases h : s.high.tail.toNat + n ≤ s.high.limit.toNat
  · rw [stepHigh (Nat.lt_of_not_le l) h]
    rcases v.high with ⟨_,empty⟩ | ⟨sep,hi⟩
    · rw [empty] at h
      have pos := size.1
      simp at h
      omega
    have ok : s.high.Fits s.high.tail n := ⟨Nat.le_refl _,hi.aligned,size.1,size.2,h⟩
    have eq := ok.noWrap
    have le : s.high.tail.toNat ≤ (s.high.advance s.high.tail n).tail.toNat := by omega
    refine ⟨issued hi ok,⟨stable v.low (Or.inr sep),
        Or.inr ⟨Nat.le_trans sep le,hi.advance ok⟩⟩,
      ⟨rfl,rfl,Nat.le_refl _,le,?_⟩⟩
    change s.low.tail.toNat + (s.high.advance s.high.tail n).tail.toNat =
      s.low.tail.toNat + s.high.tail.toNat + n
    omega
  rw [stepFail (Nat.lt_of_not_le l) (Nat.lt_of_not_le h)]
  exact ⟨⟨size,fun _ h => nomatch h⟩,v,Progress.refl _⟩

theorem Valid.run (v : Valid s r bank) (ns : List Nat) (sizes : ∀ n ∈ ns, Pages n) :
    let out := s.run ns
    out.1.map Event.size = ns ∧ Chain bank r out.1 ∧
    Valid out.2 (residual r out.1) bank ∧ Progress s out.2 (out.1.map Event.bytes).sum := by
  induction ns generalizing s r with
  | nil => exact ⟨rfl,.nil,v,.refl _⟩
  | cons n ns ih =>
    obtain ⟨event,valid,head⟩ := v.step (sizes n (by simp))
    obtain ⟨length,chain,last,rest⟩ := ih valid (fun _ mem => sizes _ (List.mem_cons_of_mem _ mem))
    exact ⟨congrArg (List.cons n) length,.cons event chain,last,head.trans rest⟩

variable {e : Event} {es : List Event}

theorem Event.free (e : Event) (r : FreeRAM) (p : Nat) :
    (e.take r).free p ↔ r.free p ∧ ¬e.covers p := by
  cases e with
  | mk addr n =>
    cases addr with
    | none => simp [take,covers]
    | some a =>
      simp only [take,FreeRAM.takeRange,afterRange,covers,Option.some.injEq,exists_eq_left']
      exact and_congr_right fun _ => by omega

/-- Every byte outside all returned intervals remains exactly as free as before. -/
theorem residual_free (r : FreeRAM) (es : List Event) (p : Nat) :
    (residual r es).free p ↔ r.free p ∧ ∀ e ∈ es, ¬e.covers p := by
  induction es generalizing r with
  | nil => simp [residual]
  | cons e es ih =>
    rw [residual,ih,Event.free]
    simp [and_assoc]

theorem Chain.origin (tr : Chain bank r es) {p : Nat} (mem : e ∈ es) (h : e.covers p) :
    r.free p := by
  induction tr with
  | nil => contradiction
  | @cons r f es first _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · obtain ⟨a,addr,lo,hi⟩ := h
      exact (first.reserved a addr).2.2 p lo hi
    exact ((f.free r p).mp (ih rest)).1

theorem Chain.disjoint (tr : Chain bank r es) :
    es.Pairwise (fun a b => ∀ p, a.covers p → ¬ b.covers p) := by
  induction tr with
  | nil => exact .nil
  | @cons r e es _ rest ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro f mem p first second
    exact ((e.free r p).mp (rest.origin mem second)).2 first

/-- The initial allocator state immediately before the descriptor request. -/
def initial (b : BootConfig) : Cursors := ⟨descriptorCursor b,highCursor b⟩

def afterMetadata (b : BootConfig) : Cursors := ⟨remainingLow b,remainingHigh b⟩

theorem initial_eq (b : BootConfig) :
    initial b = ofTails b (BitVec.ofNat 64 (metaStart b)) (highStart (layoutFor b)) := rfl

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def blocks (real : BootImage) : List Event → IProp GF
  | [] => iprop(emp)
  | ⟨none,_⟩ :: es => blocks real es
  | ⟨some a,n⟩ :: es =>
    iprop(Early.block a n (fun j => real.byte (a.toNat + j)) ∗ blocks real es)

/-- A single separation for the entire run. Failed requests contribute
no block, and all successful blocks carry the original physical bytes. -/
theorem Chain.take (tr : Chain machine.ram r es) (real : BootImage) :
    real.pool r.free ⊢@{IProp GF} blocks real es ∗ real.pool (residual r es).free := by
  induction tr with
  | nil => exact emp_sep.2
  | @cons r e es first rest ih =>
    rcases e with ⟨_|a,n⟩
    · exact ih
    have ⟨inside,_,fresh⟩ := first.reserved a rfl
    have take : real.pool r.free ⊢@{IProp GF}
        Early.block a n (fun j => real.byte (a.toNat + j)) ∗ real.pool (r.takeRange a n).free := by
      refine real.pool_bytes curCtx a _ n inside ?_ fresh (fun _ hp => hp)
      intro j hj
      rw [(BootImage.ram_offset inside j hj).2]
    rw [blocks,residual]
    simp only [Event.take] at ih ⊢
    iintro H
    icases take $$ H with ⟨Ha,H⟩
    icases ih $$ H with ⟨Hs,H⟩
    iframe

end Cursors
end M0.Runtime.Pools

namespace M0.Runtime.Input
open MachCSL M0.Allocator M0.Regions.Normalize Iris Iris.BI Iris.ProofMode Geometry Pools

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

theorem poolValid (h : Suitable i.config) :
    (Cursors.initial i.config).Valid (i.tailPool.takeRows program.rows) machine.ram := by
  refine ⟨i.lowBefore h,?_⟩
  rcases (Pools.range (i.validLayout h) h.prefer).1 with empty | active
  · exact Or.inl ⟨empty.1,empty.2.1⟩
  exact Or.inr ⟨Nat.le_trans (Nat.le_of_eq (Pools.lowEnd_eq _))
      (Nat.le_trans (Nat.min_le_right ..) active.1),
    i.highBefore h (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt active.1 active.2.2.1)
      active.2.2.2.1)⟩

/-- The first request agrees with the independent descriptor reservation,
including the case where the AP allocations exactly fill the low pool. -/
theorem descriptorStep (h : Suitable i.config) :
    (Cursors.initial i.config).step (FrameMeta.bytesFor i.config.ram) =
      (some (selectedCursor i.config).tail,Cursors.afterMetadata i.config) := by
  have tail : (descriptorCursor i.config).tail.toNat = metaStart i.config :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (h.room i.supported.valid).low (by decide))
  have lim : (descriptorCursor i.config).limit.toNat = min i.config.dtbStart (2^32) :=
    Pools.lowEnd_eq _
  by_cases low : lowRoom i.config
  · have fits : (descriptorCursor i.config).tail.toNat + FrameMeta.bytesFor i.config.ram ≤
        (descriptorCursor i.config).limit.toNat := by rw [tail,lim]; exact low
    rw [Cursors.stepLow (s := Cursors.initial i.config) fits]
    simp only [Cursors.initial,Cursors.afterMetadata,selectedCursor,remainingLow,remainingHigh,
      ite_eq_left low]
  have short : (descriptorCursor i.config).limit.toNat <
      (descriptorCursor i.config).tail.toNat + FrameMeta.bytesFor i.config.ram := by
    rw [lim,tail]
    exact Nat.lt_of_not_le low
  rw [Cursors.stepHigh (s := Cursors.initial i.config) short (i.fallback h low).2.2]
  simp only [Cursors.initial,Cursors.afterMetadata,selectedCursor,remainingLow,remainingHigh,
    ite_eq_right low]

theorem afterValid (h : Suitable i.config) :
    (Cursors.afterMetadata i.config).Valid i.afterDescriptors machine.ram := by
  have pages : Cursors.Pages (FrameMeta.bytesFor i.config.ram) :=
    ⟨Nat.mul_pos (FrameMeta.countBounds i.supported.valid).1 (by decide),Nat.mul_mod_left ..⟩
  have result := (i.poolValid h).step pages
  rw [i.descriptorStep h] at result
  exact result.2.1

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem takeSequence (h : Suitable i.config)
    (ns : List Nat) (pages : ∀ n ∈ ns, Cursors.Pages n) (real : BootImage) :
    let es := ((Cursors.afterMetadata i.config).run ns).1
    let d := (selectedCursor i.config).tail
    real.pool (i.tailPool.takeRows program.rows).free ⊢@{IProp GF}
      Early.block d (FrameMeta.bytesFor i.config.ram) (fun j => real.byte (d.toNat + j)) ∗
      Cursors.blocks real es ∗ real.pool (Cursors.residual i.afterDescriptors es).free := by
  have take := ((i.afterValid h).run ns pages).2.1.take (GF := GF) real
  have desc := i.takeDescriptors (GF := GF) h real
  dsimp only at desc ⊢
  unfold afterDescriptors at take ⊢
  iintro H
  icases desc $$ H with ⟨Hd,H⟩
  iframe Hd
  iapply take $$ H

end M0.Runtime.Input
