import M0.Runtime.Geometry.PoolSequence
import M0.Runtime.Allocation.Progress

/-! AP requests consist of one contiguous, page-rounded pointer table and
one page per secondary hart. The two-pool ownership calculation allows
fallback. The linked AP copy loop uses the special case where all those
requests fit below the low limit. -/

namespace M0.Runtime.Pools
open MachCSL M0.Allocator M0.Regions.Normalize M0.Processors

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

namespace Cursors

variable {s t : Cursors} {r q : FreeRAM} {bank : RamBank} {n k : Nat}

theorem run_append (s : Cursors) (xs ys : List Nat) :
    s.run (xs ++ ys) =
      ((s.run xs).1 ++ ((s.run xs).2.run ys).1, ((s.run xs).2.run ys).2) := by
  induction xs generalizing s with
  | nil => simp [Cursors.run]
  | cons x xs ih =>
    simp only [List.cons_append,run,ih]

theorem residual_append (r : FreeRAM) (es fs : List Event) :
    residual r (es ++ fs) = residual (residual r es) fs := by
  induction es generalizing r with
  | nil => rfl
  | cons e es ih => exact ih (e.take r)

def space (s : Cursors) :=
  (s.low.limit.toNat - s.low.tail.toNat) + (s.high.limit.toNat - s.high.tail.toNat)

def Success (es : List Event) := ∀ e ∈ es, e.address ≠ none

theorem Valid.upper (v : Valid s r bank) :
    s.high.tail.toNat ≤ s.high.limit.toNat ∧
    s.high.tail.toNat % 4096 = 0 ∧ s.high.limit.toNat % 4096 = 0 := by
  rcases v.high with empty | active
  · rw [empty.1,empty.2]; decide
  exact ⟨active.2.ordered,active.2.aligned,active.2.endAligned⟩

theorem Progress.spent (p : Progress s t n) (v : Valid s r bank) (w : Valid t q bank) :
    t.space + n = s.space := by
  have a := v.low.ordered
  have b := v.upper.1
  have c := w.low.ordered
  have d := w.upper.1
  have e := p.total
  unfold space
  rw [p.lowEnd] at c ⊢
  rw [p.highEnd] at d ⊢
  omega

private theorem Event.full {e : Event} (success : e.address ≠ none) : e.bytes = e.size := by
  unfold bytes
  cases h : e.address with
  | none => contradiction
  | some _ => rfl

theorem Valid.total (v : Valid s r bank) (ns : List Nat)
    (pages : ∀ n ∈ ns, Pages n) (ok : Success (s.run ns).1) :
    (s.run ns).2.space + ns.sum = s.space := by
  obtain ⟨sizes,_,last,p⟩ := v.run ns pages
  have all : (s.run ns).1.map Event.bytes = ns :=
    (List.map_congr_left fun e mem => Event.full (ok e mem)).trans sizes
  rw [all] at p
  exact p.spent v last

private theorem Valid.one (v : Valid s r bank) (req : Pages n) (ok : (s.step n).1 ≠ none) :
    (s.step n).2.space + n = s.space := by
  obtain ⟨_,w,p⟩ := v.step req
  rw [Event.full ok] at p
  exact p.spent v w

/-- Page requests can use the combined free space without losing any
bytes to alignment or fragmentation. -/
theorem Valid.pages (v : Valid s r bank) (fit : k * 4096 ≤ s.space) :
    Success (s.run (List.replicate k 4096)).1 := by
  induction k generalizing s r with
  | zero => simp [Success,Cursors.run]
  | succ k ih =>
    have ok : (s.step 4096).1 ≠ none := by
      intro bad
      obtain ⟨lo,hi⟩ := (failed ..).mp bad
      have a := v.low.aligned
      have b := v.low.endAligned
      have c := v.upper
      unfold space at fit
      omega
    have size : Pages 4096 := by unfold Pages; decide
    have spent := v.one size ok
    have rest := ih (v.step size).2.1 (by omega)
    rw [List.replicate_succ,Cursors.run]
    intro e mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ok
    exact rest _ tail

/-- After the low suffix is exhausted, any number of fitting pages is
served from the high pool without moving the low cursor. -/
theorem Valid.highPages (v : Valid s r bank) (low : s.low.limit.toNat < s.low.tail.toNat + 4096)
    (space : s.high.tail.toNat + k * 4096 ≤ s.high.limit.toNat) :
    let out := s.run (List.replicate k 4096)
    Success out.1 ∧ out.2.low = s.low ∧
      out.2.high.tail.toNat = s.high.tail.toNat + k * 4096 := by
  have room : k * 4096 ≤ s.space := by unfold Cursors.space; omega
  refine ⟨v.pages room,?_⟩
  clear room
  induction k generalizing s r with
  | zero => simp [Cursors.run]
  | succ k ih =>
    have first := stepHigh (s := s) low (by omega)
    have size : Pages 4096 := by unfold Pages; decide
    have nextValid := (v.step size).2.1
    have move := (v.step size).2.2.total
    rw [first] at nextValid move
    change s.low.tail.toNat + (s.high.advance s.high.tail 4096).tail.toNat =
      s.low.tail.toNat + s.high.tail.toNat + 4096 at move
    have enough : (s.high.advance s.high.tail 4096).tail.toNat + k * 4096 ≤
        s.high.limit.toNat := by omega
    have rest := ih nextValid low enough
    rw [List.replicate_succ,Cursors.run,first]
    exact ⟨rest.1,rest.2.trans (by dsimp; omega)⟩

end Cursors

namespace AP
open Cursors

def requests (n : Nat) : List Nat :=
  if 1 < n then Request.bytesFor n :: List.replicate (n-1) 4096 else []

/-- These particular requests need only a combined capacity check. -/
def Enough (s : Cursors) (n : Nat) : Prop :=
  Request.bytesFor n + (n-1) * 4096 ≤ s.space

/-- The indivisible pointer table is no larger than the AP pages that
follow it. Thus if their total fits, at least one pool holds the table. -/
theorem Enough.table {s : Cursors} {n : Nat} (multi : 1 < n) (h : Enough s n) :
    s.low.tail.toNat + Request.bytesFor n ≤ s.low.limit.toNat ∨
    s.high.tail.toNat + Request.bytesFor n ≤ s.high.limit.toNat := by
  have bound : Request.bytesFor n ≤ (n-1)*4096 := by unfold Request.bytesFor; omega
  have pos : 0 < Request.bytesFor n := by unfold Request.bytesFor; omega
  unfold Enough space at h
  omega

private theorem tablePages {n : Nat} (multi : 1 < n) : Pages (Request.bytesFor n) := by
  unfold Pages Request.bytesFor
  omega

theorem pages (n : Nat) : ∀ k ∈ requests n, Pages k := by
  unfold requests
  split
  · rename_i multi
    intro k mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact tablePages multi
    rw [(List.mem_replicate.mp tail).2]
    unfold Pages
    decide
  simp

theorem budget (n : Nat) : (requests n).sum = Request.bytesFor n + (n-1)*4096 := by
  rw [requests]
  split
  · rw [List.sum_cons,List.sum_replicate_nat]
  rw [List.sum_nil]
  unfold Request.bytesFor
  omega

theorem success_iff {r : FreeRAM} {bank : RamBank} {s : Cursors} (v : s.Valid r bank) (n : Nat) :
    Success (s.run (requests n)).1 ↔ Enough s n := by
  by_cases multi : 1 < n
  · constructor
    · intro ok
      have space := v.total _ (pages n) ok
      rw [budget] at space
      unfold Enough
      omega
    intro total
    have one := total.table multi
    unfold Enough at total
    have ok : (s.step (Request.bytesFor n)).1 ≠ none := by
      rw [ne_eq,Cursors.failed]
      omega
    have spent := v.one (tablePages multi) ok
    have rest := (v.step (tablePages multi)).2.1.pages (k := n-1) (by omega)
    rw [requests,ite_eq_left multi,Cursors.run]
    intro e mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ok
    exact rest _ tail
  rw [requests,ite_eq_right multi,Cursors.run]
  have zero : n-1 = 0 := by omega
  simp [Success,Enough,Request.bytesFor,zero]

section Ownership
open Iris Iris.BI
variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- The table need not be adjacent to the AP pages. With enough combined
capacity every call returns its own block, and both suffixes stay valid. -/
theorem reserve {r : FreeRAM} {s : Cursors} {n : Nat} (v : s.Valid r machine.ram)
    (space : Enough s n) (real : BootImage) :
    let out := s.run (requests n)
    Success out.1 ∧ out.1.Pairwise (fun a b => ∀ p, a.covers p → ¬ b.covers p) ∧
      out.2.Valid (residual r out.1) machine.ram ∧
      (real.pool r.free ⊢@{IProp GF} blocks real out.1 ∗ real.pool (residual r out.1).free) := by
  obtain ⟨_,chain,valid,_⟩ := v.run _ (pages n)
  exact ⟨(success_iff v n).mpr space,chain.disjoint,valid,chain.take real⟩

end Ownership

section Linked
open M0.Runtime.Allocation

/-- State immediately before the table request. -/
def start (b : BootConfig) : Cursors := ⟨lowInitial b,highCursor b⟩

def events (b : BootConfig) (j : Nat) : List Event :=
  (if 1 < b.harts then [⟨some (table b),Request.bytesFor b.harts⟩] else []) ++
  (List.range j).map (fun k => ⟨some (dst b k),4096⟩)

private def sizes (b : BootConfig) (j : Nat) :=
  (if 1 < b.harts then [Request.bytesFor b.harts] else []) ++ List.replicate j 4096

private theorem events_succ (b : BootConfig) (j : Nat) :
    events b (j+1) = events b j ++ [⟨some (dst b j),4096⟩] := by
  simp [events,List.range_succ,List.append_assoc]

variable {b : BootConfig} {j : Nat}

private theorem runThrough (p : Plan b) (count : j ≤ b.harts - 1) :
    (start b).run (sizes b j) = (events b j,⟨cursor b j,highCursor b⟩) := by
  induction j with
  | zero =>
    by_cases multi : 1 < b.harts
    · have first := Cursors.stepLow (s := start b) (n := Request.bytesFor b.harts)
        (p.tableFits multi).2.2.2.2
      simp only [sizes,events,ite_eq_left multi,List.replicate_zero,List.range_zero,
        List.map_nil,List.append_nil,Cursors.run,first]
      rw [← p.firstCursor multi]
      rfl
    have one := p.valid.hartsPos
    simp only [sizes,events,ite_eq_right multi,List.replicate_zero,List.range_zero,
      List.map_nil,List.append_nil,Cursors.run]
    rw [← p.skipCursor (by omega)]
    rfl
  | succ j ih =>
    have sizes_succ : sizes b (j+1) = sizes b j ++ [4096] := by
      rw [sizes,sizes,List.replicate_succ',List.append_assoc]
    have nextPage := Cursors.stepLow (s := ⟨cursor b j,highCursor b⟩) (n := 4096)
      (p.nextFits count).2.2.2.2
    rw [sizes_succ,run_append,ih (Nat.le_of_lt count),events_succ]
    simp only [Cursors.run,nextPage]
    rw [← p.nextCursor count]
    rfl

/-- The general allocation model agrees with every address used by
the current low-pool AP implementation, including the single-hart skip. -/
theorem linked (p : Plan b) :
    (start b).run (requests b.harts) = (events b (b.harts-1),Cursors.initial b) := by
  have eq : requests b.harts = sizes b (b.harts-1) := by
    unfold requests sizes
    split
    · rfl
    rw [show b.harts-1 = 0 by omega]
    rfl
  rw [eq]
  exact runThrough p (Nat.le_refl _)

theorem residual_eq (b : BootConfig) (r : FreeRAM) (j : Nat) :
    residual r (events b j) = remaining b r j := by
  induction j with
  | zero =>
    simp only [events,List.range_zero,List.map_nil,List.append_nil,remaining,reserveTable]
    split <;> rfl
  | succ j ih =>
    rw [events_succ,residual_append,ih]
    rfl

end Linked

end AP

end M0.Runtime.Pools

namespace M0.Runtime.Input
open MachCSL M0.Allocator M0.Regions.Normalize Geometry Allocation Pools Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

/-- Reserve the program windows before issuing any AP requests. -/
def beforeAllocation (pa : PAddr) (dt : File) : FreeRAM :=
  (beforeCopies pa dt).takeRows program.rows

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

private theorem initialFree (h : Suitable i.config) :
    Cursor.Valid (beforeAllocation pa dt) (initialFor (layoutFor i.config)) i.config.ram := by
  have v := i.validLayout h
  have full := initialFor_valid (r := beforeCopies pa dt) v (i.gapFree h)
  have start : (initialFor (layoutFor i.config)).tail.toNat = Tail.apPA.toNat :=
    v.mainSize.1.trans (Tail.apStart _).symm
  refine { full with free := ?_ }
  intro p lo hi
  refine ⟨full.free p lo hi,?_⟩
  intro pc hpc
  have before := Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp ProgramLayout.below pc hpc))
    Tail.above
  exact Or.inr (by omega)

theorem apValid (h : Suitable i.config) :
    (AP.start i.config).Valid (beforeAllocation pa dt) machine.ram := by
  have plan := fromInput i (i.validLayout h) (h.room i.supported.valid)
  have low := (plan.initialLow (i.initialFree h)).widen i.supported.bank
  refine ⟨low,?_⟩
  rcases (i.poolValid h).high with empty | ⟨apart,high⟩
  · exact Or.inl empty
  refine Or.inr ⟨apart,{high with free := ?_}⟩
  intro p lo hi
  have free := high.free p lo hi
  exact ⟨free.1.1,free.2⟩

theorem apChain (h : Suitable i.config) :
    Cursors.Chain machine.ram (beforeAllocation pa dt) (AP.events i.config (i.config.harts-1)) := by
  have plan := fromInput i (i.validLayout h) (h.room i.supported.valid)
  have chain := ((i.apValid h).run _ (AP.pages i.config.harts)).2.1
  rw [AP.linked plan] at chain
  exact chain

/-- The byte-level residual is exactly the previously used bulk reservation,
even though the table and pages were now removed individually. -/
theorem apResidual (h : Suitable i.config) :
    (Cursors.residual (beforeAllocation pa dt) (AP.events i.config (i.config.harts-1))).free =
      (i.tailPool.takeRows program.rows).free := by
  have plan := fromInput i (i.validLayout h) (h.room i.supported.valid)
  rw [AP.residual_eq,plan.finalFree (i.initialFree h)]
  funext p
  apply propext
  exact ⟨fun ⟨⟨old,code⟩,ap⟩ => ⟨⟨old,ap⟩,code⟩,fun ⟨⟨old,ap⟩,code⟩ => ⟨⟨old,code⟩,ap⟩⟩

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem takeAP (h : Suitable i.config) (real : BootImage) :
    real.pool (beforeAllocation pa dt).free ⊢@{IProp GF}
      Cursors.blocks real (AP.events i.config (i.config.harts-1)) ∗
      real.pool (i.tailPool.takeRows program.rows).free := by
  have take := (i.apChain h).take (GF := GF) real
  rw [i.apResidual h] at take
  exact take

/-- Separate the AP table and page copies, the entire descriptor array,
and all successful later allocations from a single boot memory resource. -/
theorem takeBootSequence (h : Suitable i.config)
    (ns : List Nat) (pages : ∀ n ∈ ns, Cursors.Pages n) (real : BootImage) :
    let es := ((Cursors.afterMetadata i.config).run ns).1
    let d := (selectedCursor i.config).tail
    real.pool (beforeAllocation pa dt).free ⊢@{IProp GF}
      Cursors.blocks real (AP.events i.config (i.config.harts-1)) ∗
      Early.block d (FrameMeta.bytesFor i.config.ram) (fun j => real.byte (d.toNat + j)) ∗
      Cursors.blocks real es ∗ real.pool (Cursors.residual i.afterDescriptors es).free := by
  have take := i.takeSequence (GF := GF) h ns pages real
  dsimp only at take ⊢
  iintro H
  icases i.takeAP h real $$ H with ⟨Hap,H⟩
  iframe Hap
  iapply take $$ H

end M0.Runtime.Input
