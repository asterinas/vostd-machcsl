import M0.Runtime.Allocation.Spill.Backing
import M0.Runtime.Allocation.Spill.Link
import M0.Runtime.Geometry.PoolAP
import M0.Runtime.Geometry.Selection.Cursors

/-! Match the actual table and every published address with a request
against the two selected pools. Ordered, aligned input rows yield
disjoint physical allocations that exclude all reserved regions. -/
namespace M0.Runtime.Allocation.Spill
open MachCSL M0.Early M0.Runtime.Pools M0.Regions.Normalize M0.Runtime.Geometry.Selection

set_option maxHeartbeats 2300000
set_option maxRecDepth 32768

variable {b : BootConfig} {l : Layout b} {rs : List Region} {j : Nat}

namespace Layout

def initial (l : Layout b) := Cursors.ofTails l.arena (table b) l.upper
def cursors (l : Layout b) (j : Nat) := Cursors.ofTails l.arena (l.lo j) (l.hi j)
def events (l : Layout b) (j : Nat) : List Cursors.Event :=
  ⟨some (table b),tableBytes b⟩ :: (List.range j).map (fun i => ⟨some (l.target i),4096⟩)

private theorem runThrough (v : l.Valid) (bound : j ≤ b.harts-1) :
    l.initial.run (tableBytes b :: List.replicate j 4096) = (l.events j,l.cursors j) := by
  induction j with
  | zero =>
    have fits : (table b).toNat + tableBytes b ≤ l.arena.lowLimit.toNat :=
      v.plan.tableEnd.symm ▸ v.fits
    have step := Cursors.stepLow (s := l.initial) (n := tableBytes b) fits
    simp only [List.replicate_zero,Cursors.run,step,events,List.range_zero,List.map_nil,
      cursors,lo_zero,hi_zero,← v.plan.advanceTable v.multi]
    rfl
  | succ j ih =>
    have last : tableBytes b :: List.replicate (j+1) 4096 =
        (tableBytes b :: List.replicate j 4096) ++ [4096] := by rw [List.replicate_succ']; rfl
    rw [last,Cursors.run_append,ih (Nat.le_of_lt bound)]
    simp only [cursors,Cursors.run,v.step bound,events,List.range_succ,List.map_append]
    rfl

theorem Valid.linked (v : l.Valid) :
    l.initial.run (AP.requests b.harts) = (l.events (b.harts-1),l.cursors (b.harts-1)) := by
  rw [AP.requests,ite_eq_left v.multi]
  exact runThrough v (Nat.le_refl _)

end Layout

def selected (b : BootConfig) (rows : Geometry.Selection.Backed rs b.ram) : Layout b :=
  ⟨rows.arena,rows.arena.highBase⟩

/-- For winners of the real selector the spare capacity is page-aligned.
The number of bytes missing below 4 GiB is exactly the high allocation. -/
theorem selectedValid {allowHigh : Bool} (p : Plan b allowHigh) (rows : Geometry.Selection.Backed rs b.ram)
    (base : rows.arena.lowBase = table b) (fits : copiesStart b ≤ rows.arena.lowLimit.toNat)
    (short : rows.arena.lowLimit.toNat < metaStart b)
    (room : rows.arena.highBase.toNat + (metaStart b - rows.arena.lowLimit.toNat)
      ≤ rows.arena.highLimit.toNat)
    (mapped : rows.arena.highBase.toNat + (metaStart b - rows.arena.lowLimit.toNat)
      ≤ linearLimit) : (selected b rows).Valid := by
  have used : (selected b rows).upperNat (b.harts-1) =
      rows.arena.highBase.toNat + (metaStart b - rows.arena.lowLimit.toNat) := by
    have low : rows.arena.lowLimit.toNat % 4096 = 0 := rows.valid.low.endAligned
    have first : copiesStart b % 4096 = 0 := by
      simpa only [copyStart,Nat.zero_mul,Nat.add_zero] using p.dst_aligned 0
    change rows.arena.highBase.toNat +
      4096 * (b.harts-1-(rows.arena.lowLimit.toNat-copiesStart b)/4096) = _
    unfold metaStart copyStart at short ⊢
    rw [template.2] at short ⊢
    omega
  have nonempty : rows.arena.highLimit ≠ 0 := by
    intro zero
    rw [zero] at room
    change _ ≤ 0 at room
    omega
  have high := rows.valid.high.resolve_left (fun h => nonempty h.2)
  refine ⟨p.spillPlan,rfl,by change rows.arena.lowBase.toNat ≤ _; rw [base],fits,short,
    (inside (soundRows rows.rows)).above.resolve_left nonempty,Nat.le_refl _,
    high.2.aligned,?_,high.2.upper,?_,Nat.le_refl _⟩
  · rw [used]; exact room
  rw [used]; exact mapped

/-- The resource chain refers to precisely the slots that the machine
code fills. No table padding or AP page can alias a reserved byte. -/
theorem selectedOwnership (rows : Geometry.Selection.Backed rs b.ram)
    (base : rows.arena.lowBase = table b) (v : (selected b rows).Valid) :
    let l := selected b rows
    let es := l.events (b.harts-1)
    Cursors.Chain b.ram (freeRows rs) es ∧
      es.Pairwise (fun a c => ∀ p, a.covers p → ¬ c.covers p) ∧
      (∀ e ∈ es, ∀ p, e.covers p → ∀ x ∈ rs, x.tag ≠ 8 → ¬ x.contains p) ∧
      (l.cursors (b.harts-1)).Valid (Cursors.residual (freeRows rs) es) b.ram := by
  have start : (selected b rows).initial = (vacant.select rs).cursors := by
    rw [Layout.initial,← base]; rfl
  have linked := v.linked
  rw [start] at linked
  have req := rows.requests _ (AP.pages b.harts)
  have last := (rows.valid.run _ (AP.pages b.harts)).2.2.1
  rw [linked] at req last
  exact ⟨req.1,req.2.1,req.2.2,last⟩

end M0.Runtime.Allocation.Spill
