import M0.Runtime.Geometry.MoveStep
import M0.Runtime.Allocation.Space

/-! Copy every word while keeping enough information to reconstruct
the source bytes in the destination, including the record padding. -/

variable {allowHigh : Bool}

namespace M0.Runtime.Geometry.Move
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Report M0.Runtime.Allocation

set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

variable {r : RegMap} {m t : Memory} {b : BootConfig} {i n : Nat} {v a z : PAddr}

theorem Window.top (h : Window a n) : (phys a).toNat + n < 2^64 := by
  obtain ⟨lo,up,_⟩ := h
  rw [phys,BitVec.toNat_sub_of_le (by change 0xffffffff00000000 ≤ a.toNat; omega)]
  change a.toNat - 0xffffffff00000000 + n < 2^64
  omega

namespace Call
variable {c : Call}

structure Moved (c : Call) (m t : Memory) (i : Nat) : Prop extends Writes m t c.target c.bytes where
  copy : ∀ j < i, ∃ v : PAddr, Word m (wordAt c.source j) 8 v ∧ Word t (wordAt c.target j) 8 v

theorem offsets (ok : Valid c) (hi : i < c.count) :
    (wordAt c.target i).toNat = c.target.toNat + 8 * i ∧
    (wordAt c.source i).toNat = c.source.toNat + 8 * i := by
  have x : c.target.toNat + 8*c.count < 2^64 := ok.2.1.top
  have y : c.source.toNat + 8*c.count < 2^64 := ok.1.top
  exact ⟨wordAt_eq (by omega),wordAt_eq (by omega)⟩

def Cells (c : Call) (m : Memory) := ∀ i < c.count,
  Has m (wordAt c.source i) 8 ∧ Has m (wordAt c.target i) 8

theorem Space.cells (space : Space c m) (ok : Valid c) : Cells c m := by
  intro i hi
  have addr := offsets ok hi
  refine ⟨hasInside space.1 ?_,hasInside space.2 ?_⟩
  all_goals simp only [View.Interval.inside,bytes]; omega

theorem Moved.extend (h : Moved c m t i) (ok : Valid c) (hi : i < c.count)
    (read : Word m (wordAt c.source i) 8 v) (cell : Has t (wordAt c.target i) 8) :
    Moved c m (put (wordAt c.target i) 8 v t) (i+1) := by
  have addr := (offsets ok hi).1
  have w := Writes.store t (wordAt c.target i) 8 v
  refine ⟨h.toWrites.trans (w.widen (by omega) (by unfold bytes; omega)),?_⟩
  intro j hj
  by_cases e : j = i
  · subst j
    exact ⟨v,read,same cell v⟩
  obtain ⟨u,read',written⟩ := h.copy j (by omega)
  have loc := (offsets (i := j) ok (by omega)).1
  exact ⟨u,read',w.keep written (Or.inr (by omega))⟩

theorem loop (p : Plan b allowHigh) (ok : Valid c) (space : Cells c m) (h : Regs c r 0)
    (hi : i ≤ c.count) :
    ∃ q : State, program.run b.ram copyPC ⟨r,m⟩ i =
      some ((if i < c.count then copyPC else copyExit),q) ∧ Regs c q.regs i ∧
        Keeps r q.regs ∧ Moved c m q.mem i := by
  induction i with
  | zero =>
    rw [ite_eq_left ok.2.2.1]
    exact ⟨_,rfl,h,.refl _,.refl _ _ _,fun _ e => False.elim (by omega)⟩
  | succ i ih =>
    obtain ⟨q,run,regs,keep,mem⟩ := ih (Nat.le_of_lt hi)
    change i < c.count at hi
    rw [ite_eq_left hi] at run
    obtain ⟨⟨v,read⟩,cell⟩ := space i hi
    have sep := ok.2.2.2
    have loc := (offsets ok hi).2
    have live := mem.keep read (by unfold apart bytes at *; omega)
    have out := mem.has cell
    exact ⟨_,transfer run (first (k := 0) (step p ok regs hi live out) rfl),regs.succ v,
      keep.trans (movedKeeps _ _),mem.extend ok hi read out⟩

end Call

open M0.Runtime.View

theorem fields {xs : Bytes} (sep : View.separated m)
    (has : hasSpan m ⟨a,8*n,xs⟩) (top : a.toNat + 8*n < 2^64) (hi : i < n) :
    Word m (wordAt a i) 8 v ↔ read xs (8 * i) 8 = v := by
  have addr := wordAt_eq (a := a) (i := i) (by omega)
  have hit : (Span.mk a (8*n) xs).covers (wordAt a i) 8 = true := by
    apply inside_iff.mp
    simp only [area,Interval.inside]
    omega
  rw [View.field sep has hit]
  simp only [Span.read,Span.offset,addr,Nat.add_sub_cancel_left]

theorem ofWords {xs : Bytes} (sep : View.separated t) (space : View.available t ⟨a.toNat,8*n⟩)
    (top : a.toNat + 8*n < 2^64)
    (h : ∀ i < n, Word t (wordAt a i) 8 (read xs (8 * i) 8)) :
    hasSpan t ⟨a,8*n,xs⟩ := by
  obtain ⟨ys,d,mem,sub,eq⟩ := View.take (base := a) space
  have has : hasSpan t ⟨a,8*n,ys⟩ := ⟨d,mem,sub,eq⟩
  refine ⟨d,mem,sub,?_⟩
  intro j hj
  change j < 8*n at hj
  refine Eq.trans ?_ (eq j hj)
  change xs j = ys j
  have hi : j/8 < n := by omega
  have r := (fields sep has top hi).mp (h _ hi)
  have f := nth_read xs (8*(j/8)) 8 (j%8) (by omega)
  rw [← r,nth_read ys _ _ _ (by omega),show 8*(j/8)+j%8 = j by omega] at f
  exact f.symm

theorem Call.Moved.hasSpan {c : Call} {xs : Bytes} (h : Moved c m t c.count) (ok : Valid c)
    (sep : View.separated m) (space : Call.Space c m)
    (shape : t.map area = m.map area) (src : View.hasSpan m ⟨c.source,c.bytes,xs⟩) :
    View.hasSpan t ⟨c.target,c.bytes,xs⟩ := by
  refine ofWords (n := c.count) (by unfold View.separated; rw [shape]; exact sep)
    (by unfold View.available; rw [shape]; exact space.2) ok.2.1.top ?_
  intro i hi
  obtain ⟨v,read,write⟩ := h.copy i hi
  rw [(fields (n := c.count) sep src ok.1.top hi).mp read]
  exact write

theorem preserve {xs : Bytes} {k : Nat} (h : Writes m t z k)
    (sep : View.separated m) (shape : t.map area = m.map area)
    (src : View.hasSpan m ⟨a,8*n,xs⟩) (top : a.toNat + 8*n < 2^64)
    (free : apart z k a (8*n)) : View.hasSpan t ⟨a,8*n,xs⟩ := by
  refine ofWords (by unfold View.separated; rw [shape]; exact sep) ?_ top ?_
  · obtain ⟨d,mem,sub⟩ := src
    unfold View.available
    rw [shape]
    exact ⟨_,List.mem_map_of_mem mem,sub.1⟩
  intro i hi
  apply h.keep ((fields sep src top hi).mpr rfl)
  have addr := wordAt_eq (a := a) (i := i) (by omega)
  unfold apart at *
  omega

end M0.Runtime.Geometry.Move
