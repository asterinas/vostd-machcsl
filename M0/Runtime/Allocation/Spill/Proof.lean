import M0.Runtime.Allocation.Spill.Issue

/-! Invariant across the complete copied-page loop, including the
iteration that first switches pools. Preserve every previously copied
doubleword even though later allocations change the CPU-local template. -/
namespace M0.Runtime.Allocation.Spill
open MachCSL LeanRV64D M0.Early M0.Runtime.Report

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

variable {b : BootConfig} {l : Layout b} {i j stop : Nat} {m t u initial : Memory} {s : State}

theorem Published.keep (h : Published l initial m i) (q : Page b (l.target i))
    (cell : Word t (slot b i) 8 (l.target i))
    (keep : ∀ {a : PAddr} {n : Nat} {w : BitVec (8*n)}, (l.target i).toNat ≤ a.toNat →
      a.toNat + n ≤ (l.target i).toNat + 4096 → Word m a n w → Word t a n w) :
    Published l initial t i := by
  obtain ⟨src,delta,f,words⟩ := h.snapshot
  refine ⟨cell,h.data.keep q keep,src,delta,f,fun k hk => ?_⟩
  obtain ⟨w,read,copy⟩ := words k hk
  have p := q.dstWord (Nat.le_of_lt hk)
  exact ⟨w,read,keep (by omega) (by omega) copy⟩

/-- Only the spill, lock and cursors can differ below the AP table.
The loop changes no memory outside its stack, the allocator and AP data. -/
structure Invariant (l : Layout b) (initial m : Memory) (j : Nat) (stop : Nat := b.harts-1) : Prop where
  backing : Backed l m stop
  fields : Fields l.arena m (l.lo j) 0 (l.hi j)
  template : Template m
  changes : Changes initial m 16
  done : ∀ i < j, Published l initial m i

private theorem retain (v : l.Valid stop) (more : j < stop) (old : i < j)
    (pub : Published l initial m i) (alloc : Issued l j m t) (w : Writes t u (l.target j) 4096) :
    Published l initial (put (slot b j) 8 (l.target j) u) i := by
  have earlier := Nat.lt_trans old more
  have low := v.plan.slotLow (Nat.le_of_lt (v.inLoop earlier))
  have slots := (v.plan.separation old (v.inLoop more)).1
  have before := Nat.le_trans (v.plan.slot_end (v.inLoop earlier)) (v.target_lower more)
  have away := Nat.le_trans (v.plan.slot_end (v.inLoop more)) (v.target_lower earlier)
  have separate := v.separated old more
  have page := v.page earlier
  refine pub.keep page
    (other (w.keep (alloc.above low pub.cell) (Or.inr before)) (Or.inr slots) _) ?_
  intro a n val lo hi word
  exact other (w.keep (alloc.above (Nat.le_trans page.low lo) word)
    (Or.inr (Nat.le_trans hi separate))) (Or.inl (Nat.le_trans away lo)) _

theorem Invariant.advance (h : Invariant l initial m j stop) (v : l.Valid stop)
    (more : j < stop) (alloc : Issued l j m t) (w : Copied t u (l.target j) 512) :
    Invariant l initial (put (slot b j) 8 (l.target j) u) (j+1) stop := by
  have page := v.page more
  have low := v.plan.slotLow (Nat.le_of_lt (v.inLoop more))
  have current := h.backing.keep alloc.toShape
  have old := current.keep w.toShape
  have src := preserveTemplate h.template alloc.toChanges
  have store := Writes.store u (slot b j) 8 (l.target j)
  have before := Nat.le_trans (v.plan.slot_end (v.inLoop more)) (v.target_lower more)
  have delta := h.changes.trans alloc.toChanges
  refine ⟨old.keep store.toShape,
    store.fields v.plan low (w.fields v.plan page.low alloc.fields),
    (src.keep v.plan w.toWrites page.low).keep v.plan store low,
    (delta.trans (.arena v.plan page.low w.toWrites)).trans (.arena v.plan low store),?_⟩
  intro i hi
  by_cases eq : i = j
  · subst i
    have data := src.copied w (old.whole j more)
    have cell := old.table j (Nat.lt_of_lt_of_le (v.inLoop more) v.plan.words.2)
    refine ⟨same cell _,data.keep page ?_,t,delta,alloc.fields,fun k hk => ?_⟩
    · intro a n val lo _ word
      exact store.keep word (Or.inl (Nat.le_trans before lo))
    obtain ⟨x,read⟩ := current.src k hk
    have loc := page.dstWord (Nat.le_of_lt hk)
    exact ⟨x,read,store.keep (w.copied k hk x read) (Or.inl (by omega))⟩
  exact retain v more (by omega) (h.done i (by omega)) alloc w.toWrites

theorem body (v : l.Valid stop) (more : j < stop) (regs : LoopRegs b j s.regs)
    (h : Invariant l initial s.mem j stop) :
    ∃ (k : Nat) (t : State), 538 ≤ k ∧ k ≤ 541 ∧
      program.run b.ram loopPC s k = some (loopNext b (j+1),t) ∧
      LoopRegs b (j+1) t.regs ∧ t.regs.get 3 = s.regs.get 3 ∧ Invariant l initial t.mem (j+1) stop := by
  obtain ⟨k,t,lo,hi,run,live,gp,ok,pa,alloc⟩ := issue v more regs h.fields
  have backing := h.backing.keep alloc.toShape
  obtain ⟨r,u,copied,updated,preserved,data⟩ :=
    copyStore v.plan v.tableMapped (v.inLoop more) (v.page more) live ok pa backing.src
      (backing.dest j more) (backing.table j (Nat.lt_of_lt_of_le (v.inLoop more) v.plan.words.2))
  exact ⟨k+524,_,by omega,by omega,transfer run copied,updated,preserved.trans gp,
    h.advance v more alloc data⟩

/-- No call results, table contents or execution costs are supplied.
The bounds count replay blocks, not instructions. -/
theorem loop (v : l.Valid stop) (regs : LoopRegs b 0 s.regs) (h : Invariant l initial s.mem 0 stop)
    (bound : j ≤ stop) :
    ∃ (k : Nat) (t : State), j*538 ≤ k ∧ k ≤ j*541 ∧
      program.run b.ram loopPC s k = some (loopNext b j,t) ∧
      LoopRegs b j t.regs ∧ t.regs.get 3 = s.regs.get 3 ∧ Invariant l initial t.mem j stop := by
  induction j with
  | zero =>
    have multi := v.multi
    rw [show loopNext b 0 = loopPC from ite_eq_left (show 0 < b.harts-1 by omega)]
    exact ⟨0,s,by decide,by decide,rfl,regs,rfl,h⟩
  | succ j ih =>
    obtain ⟨k,t,lo,hi,run,live,gp,inv⟩ := ih (Nat.le_of_lt bound)
    obtain ⟨n,u,lo',hi',executed,regs',gp',inv'⟩ := body v bound live inv
    rw [show loopNext b j = loopPC from ite_eq_left (v.inLoop bound)] at run
    exact ⟨k+n,u,by omega,by omega,transfer run executed,regs',gp'.trans gp,inv'⟩

end M0.Runtime.Allocation.Spill
