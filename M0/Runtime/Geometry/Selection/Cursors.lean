import M0.Runtime.Geometry.Selection.Safety
import M0.Runtime.Geometry.PoolCalls

/-! Connect a normalized table to the two-cursor allocator. The ownership
theorem works for ordered tables with a low pool. The machine calls read
the four selected endpoints directly, with no boot-layout hypothesis. -/
namespace M0.Runtime.Geometry.Selection
open MachCSL M0.Bare M0.Mapped M0.Early M0.Regions.Normalize M0.FrameMeta
open M0.Runtime.Pools M0.Runtime.Allocation

set_option maxHeartbeats 1600000

def Winners.cursors (s : Winners) : Cursors := ⟨⟨s.a,s.z⟩,⟨s.u,s.w⟩⟩

def Winners.Aligned (s : Winners) :=
  s.a.toNat % 4096 = 0 ∧ s.z.toNat % 4096 = 0 ∧
  s.u.toNat % 4096 = 0 ∧ s.w.toNat % 4096 = 0

variable {rs : List Region} {bank : RamBank}

theorem aligned (t : Extrema.Table rs) : (vacant.select rs).Aligned := by
  have go (xs : List Region) (sub : xs ⊆ rs) (s : Winners) (h : s.Aligned) :
      (s.select xs).Aligned := by
    induction xs generalizing s with
    | nil => exact h
    | cons x xs ih =>
      apply ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      obtain ⟨_,a,n,top⟩ := t.entries x (sub List.mem_cons_self)
      have stop : x.stop % 4096 = 0 := by
        rw [Region.stop,Nat.add_mod,a,n]
      by_cases tag : x.tag = 8
      · have lo : min x.stop (2^32) < 2^64 := by omega
        have hi : max x.start.toNat (2^32) < 2^64 := by omega
        unfold Winners.Aligned at h
        rw [Winners.step,ite_eq_left tag,Winners.Aligned,Winners.replace]
        cases s.keep x <;> cases s.take x <;>
          simp only [Bool.false_eq_true,ite_false,ite_true,BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt top,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi] <;> omega
      rwa [Winners.step,ite_eq_right tag]
  exact go rs (fun _ h => h) vacant (by unfold Winners.Aligned; decide)

/-- A contiguous request is accepted only if it fits in a single usable row. -/
def freeRows (rs : List Region) : FreeRAM where
  free := Extrema.usable rs
  allows a n := rs.any fun x => decide (x.tag = 8 ∧ x.start.toNat ≤ a.toNat ∧ a.toNat + n ≤ x.stop)
  sound := by
    intro a n ok p lo hi
    obtain ⟨x,m,h⟩ := List.any_eq_true.mp ok
    obtain ⟨tag,left,right⟩ := of_decide_eq_true h
    exact ⟨x,m,tag,Nat.le_trans left lo,Nat.lt_of_lt_of_le hi right⟩

/-- Only usable rows need physical backing. A reserved prefix may start at zero.
The existing cursor invariant requires a real low pool, but allows a missing high pool. -/
structure Backed (rs : List Region) (bank : RamBank) : Prop where
  rows : Extrema.Table rs
  insideBank : ∀ x ∈ rs, x.tag = 8 → bank.base ≤ x.start.toNat ∧ x.stop ≤ bank.limit
  low : ∃ x ∈ rs, x.tag = 8 ∧ x.start.toNat < 2^32

theorem Backed.valid (b : Backed rs bank) :
    (vacant.select rs).cursors.Valid (freeRows rs) bank := by
  have ok := soundRows b.rows
  have ins := inside ok
  have pos : 0 < (vacant.select rs).low := by
    obtain ⟨x,m,tag,lo⟩ := b.low
    have bounds := (Winners.maxima (s := vacant) ⟨Nat.le_refl _,Nat.le_refl _⟩ ok
      (vacant.select rs).low (vacant.select rs).high).mp ⟨Nat.le_refl _,Nat.le_refl _⟩
    have sz := (bounds.2 x m tag).1
    have active := (ok x m).1
    unfold lowBytes at sz
    omega
  have valid {a z : Addr} (row : FromRow rs a z) (ha : a.toNat % 4096 = 0)
      (hz : z.toNat % 4096 = 0) :
      (a = 0 ∧ z = 0) ∨ Allocator.Cursor.Valid (freeRows rs) ⟨a,z⟩ bank := by
    rcases row with e | ⟨x,m,tag,left,lt,right⟩
    · exact .inl e
    obtain ⟨l,r⟩ := b.insideBank x m tag
    exact .inr ⟨Nat.le_trans l left,Nat.le_of_lt lt,Nat.le_trans right r,ha,hz,
      fun _ lo hi => ⟨x,m,tag,Nat.le_trans left lo,Nat.lt_of_lt_of_le hi right⟩⟩
  obtain ⟨a,z,u,w⟩ := aligned b.rows
  rcases valid ins.low a z with empty | lo
  · rw [Winners.low,empty.1,empty.2] at pos
    omega
  refine ⟨lo,?_⟩
  rcases valid ins.high u w with empty | hi
  · exact .inl empty
  rcases ins.above with zero | cut
  · have ord := hi.ordered
    change (vacant.select rs).u.toNat ≤ (vacant.select rs).w.toNat at ord
    rw [zero] at ord
    exact .inl ⟨BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero ord),zero⟩
  exact .inr ⟨Nat.le_trans ins.below cut,hi⟩

theorem Backed.requests (b : Backed rs bank) (ns : List Nat) (pages : ∀ n ∈ ns, Cursors.Pages n) :
    let es := ((vacant.select rs).cursors.run ns).1
    Cursors.Chain bank (freeRows rs) es ∧
    es.Pairwise (fun a c => ∀ p, a.covers p → ¬ c.covers p) ∧
    ∀ e ∈ es, ∀ p, e.covers p → ∀ x ∈ rs, x.tag ≠ 8 → ¬ x.contains p := by
  have chain := (b.valid.run ns pages).2.1
  exact ⟨chain,chain.disjoint,fun _ m _ h _ r tag => b.rows.reserved (chain.origin m h) r tag⟩

def Backed.arena (b : Backed rs bank) : Arena :=
  let s := vacant.select rs
  ⟨bank,s.a,s.z,s.u,s.w,(inside (soundRows b.rows)).below⟩

theorem Backed.calls (b : Backed rs bank) {pre : Early.State} {f : CallFrame}
    (image : imageBank.Within bank) (low : 4096 ≤ (vacant.select rs).a.toNat)
    (fields : Fields b.arena pre.mem (vacant.select rs).a 0 (vacant.select rs).u f)
    (stack : pre.regs.get 2 = f.sp) (ns : List Nat) (bounded : ∀ n ∈ ns, Batch.Bounded n) :
    Batch.Result b.arena pre (vacant.select rs).cursors ns (freeRows rs) bank f :=
  Batch.verify image ns bounded b.valid ⟨fields,stack,low,rfl,rfl⟩

end M0.Runtime.Geometry.Selection
