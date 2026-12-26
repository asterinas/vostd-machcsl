import M0.Runtime.Allocation.Plan

/-! An inductive account of the actual free suffix. Each step uses
Cursor.Valid.advance for one page and retains an exact description of
which bytes were removed. No reservation is made on the single-hart path. -/

namespace M0.Runtime.Allocation
open MachCSL M0.Regions.Normalize M0.Allocator M0.Processors

def reserveTable (b : BootConfig) (r : FreeRAM) :=
  if 1 < b.harts then r.takeRange (table b) (Request.bytesFor b.harts) else r

def remaining (b : BootConfig) (r : FreeRAM) : Nat → FreeRAM
  | 0 => reserveTable b r
  | j+1 => (remaining b r j).takeRange (dst b j) 4096

structure Progress (b : BootConfig) (r : FreeRAM) (j : Nat) : Prop where
  count : j ≤ b.harts - 1
  valid : Cursor.Valid (remaining b r j) (cursor b j) b.ram
  exactFree : ∀ q, (remaining b r j).free q ↔
    r.free q ∧ (q < (table b).toNat ∨ copyStart b j ≤ q)

variable {b : BootConfig} {r : FreeRAM} {j : Nat}

/-- Restrict the free suffix to the low pool without consuming any of
the memory above the allocator's physical-address boundary. -/
theorem Plan.initialLow (p : Plan b) (v : Cursor.Valid r (initialFor (layoutFor b)) b.ram) :
    Cursor.Valid r (lowInitial b) b.ram := by
  have earlier : (table b).toNat ≤ metaStart b := by
    rw [p.base]
    exact Nat.le_trans (Nat.le_add_right _ _) (p.copyBound (j := 0) (Nat.zero_le _)).2.1
  have bound : (Pools.lowEnd (layoutFor b)).toNat ≤ b.dtb.toNat := by
    rw [Pools.lowEnd_eq,p.valid.dtb_toNat]
    exact Nat.min_le_left ..
  refine ⟨v.lower,Nat.le_trans earlier (Nat.le_of_lt p.end_low),Nat.le_trans bound v.upper,
    v.aligned,?_,fun q lo hi => v.free q lo (Nat.lt_of_lt_of_le hi bound)⟩
  change (Pools.lowEnd (layoutFor b)).toNat % 4096 = 0
  rw [Pools.lowEnd_eq]
  have page := p.layout.dtbPage
  omega

theorem Plan.start (p : Plan b) (v : Cursor.Valid r (initialFor (layoutFor b)) b.ram) :
    Progress b r 0 := by
  have low := p.initialLow v
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · rw [remaining, reserveTable]
    split
    · rename_i lo
      rw [← p.firstCursor lo]
      exact low.advance (p.tableFits lo)
    · rename_i one
      have := p.valid.hartsPos
      rw [← p.skipCursor (by omega)]
      exact low
  · intro q
    rw [remaining, reserveTable, copyStart, Nat.zero_mul, Nat.add_zero, copiesStart, ← p.base]
    split
    · rfl
    · rename_i one
      have zero : Request.bytesFor b.harts = 0 := by unfold Request.bytesFor; omega
      rw [zero]
      exact ⟨fun h => ⟨h, by omega⟩, And.left⟩

theorem Progress.step (prev : Progress b r j) (p : Plan b) (more : j < b.harts - 1) :
    Progress b r (j + 1) := by
  refine ⟨more, ?_, ?_⟩
  · rw [remaining, ← p.nextCursor more]
    exact prev.valid.advance (p.nextFits more)
  · intro q
    have low : (table b).toNat ≤ copyStart b j := by
      rw [p.base]
      exact Nat.le_trans (Nat.le_add_right _ _) (p.copyBound prev.count).1
    rw [remaining]
    change afterRange (remaining b r j).free (dst b j) 4096 q ↔ _
    rw [afterRange, prev.exactFree, p.dst_eq prev.count, Allocation.step]
    exact ⟨fun ⟨⟨h,_⟩,_⟩ => ⟨h, by omega⟩, fun ⟨h,_⟩ => ⟨⟨h, by omega⟩, by omega⟩⟩

theorem Plan.progress (p : Plan b) (v : Cursor.Valid r (initialFor (layoutFor b)) b.ram)
    (hj : j ≤ b.harts - 1) : Progress b r j := by
  induction j with
  | zero => exact p.start v
  | succ j ih => exact (ih (Nat.le_of_lt hj)).step p hj

theorem Progress.next (prev : Progress b r j) (p : Plan b) (more : j < b.harts - 1) :
    (cursor b j).Fits (dst b j) 4096 ∧ b.ram.contains (dst b j) 4096 ∧
    available (remaining b r j).free (dst b j) 4096 :=
  ⟨p.nextFits more, prev.valid.inside (p.nextFits more), prev.valid.available (p.nextFits more)⟩

/-- The exact final free pool equals the bulk reservation used to build
the execution state, including when its size is zero. -/
theorem Plan.finalFree (p : Plan b) (v : Cursor.Valid r (initialFor (layoutFor b)) b.ram) :
    (remaining b r (b.harts - 1)).free =
      (r.takeRange Input.Tail.apPA (Input.Tail.apSize b)).free := by
  have last := p.progress v (Nat.le_refl _)
  funext q
  apply propext
  rw [last.exactFree, p.table_eq]
  change _ ↔ afterRange r.free Input.Tail.apPA (Input.Tail.apSize b) q
  rw [afterRange, Input.Tail.apEnd]
  rfl

theorem Plan.nextMetadata (p : Plan b) (v : Cursor.Valid r (initialFor (layoutFor b)) b.ram) :
    let c := cursor b (b.harts - 1)
    c.tail.toNat = metaStart b ∧ c.Fits c.tail (FrameMeta.bytesFor b.ram) ∧
    available (remaining b r (b.harts - 1)).free c.tail (FrameMeta.bytesFor b.ram) := by
  have last := p.progress v (Nat.le_refl _)
  let c := cursor b (b.harts - 1)
  have base : c.tail.toNat = metaStart b := p.dst_eq (Nat.le_refl _)
  have lim : c.limit.toNat = min b.dtbStart (2^32) := Pools.lowEnd_eq _
  have fits : c.Fits c.tail (FrameMeta.bytesFor b.ram) := by
    apply last.valid.fitsPages (FrameMeta.countBounds p.valid).1
    change c.tail.toNat + FrameMeta.bytesFor b.ram ≤ c.limit.toNat
    rw [base, lim]
    exact p.capacity
  exact ⟨base, fits, last.valid.available fits⟩

end M0.Runtime.Allocation
