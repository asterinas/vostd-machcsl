import M0.Runtime.Metadata.Borrow.Captured.Spare

/-! A one-page allocation for a missing table uses the same low-first
cursors as the earlier descriptor request. RAM membership and ownership
are separate from reachability through the active direct map. -/
namespace M0.Runtime.Metadata.Borrow.Captured
open MachCSL M0.Early M0.Allocator Pools Allocation M0.Regions.Normalize

set_option maxRecDepth 32768
set_option maxHeartbeats 800000

structure Supply (b : BootConfig) (s : Cursors) (r : FreeRAM) : Prop where
  valid : s.Valid r b.ram
  above : (table b).toNat ≤ s.low.tail.toNat
  low : s.low.limit = (Arena.ofBoot b).lowLimit
  high : s.high.limit = (Arena.ofBoot b).highLimit
  spare : Spare b s r

variable {b : BootConfig} {s : Cursors} {r : FreeRAM} {bank : RamBank} {a : PAddr}

private theorem limits (b : BootConfig) :
    (remainingLow b).limit = (Arena.ofBoot b).lowLimit ∧
    (remainingHigh b).limit = (Arena.ofBoot b).highLimit := by
  unfold remainingLow remainingHigh
  split <;> exact ⟨rfl,rfl⟩

/-- Restrict the board-level free pool to RAM advertised to this kernel. -/
theorem Supply.afterMetadata (p : Plan b)
    (v : (Cursors.afterMetadata b).Valid r bank)
    (start : Input.Tail.apPA.toNat ≤ (Cursors.afterMetadata b).low.tail.toNat)
    (spare : Spare b (Cursors.afterMetadata b) r) :
    Supply b (Cursors.afterMetadata b) r := by
  obtain ⟨lo,hi⟩ := limits b
  rw [← p.table_eq] at start
  have lower := Nat.le_trans (Nat.le_of_lt p.bottom) start
  have upper : (remainingLow b).limit.toNat ≤ b.ram.limit := by
    rw [lo]
    change (lowEnd (layoutFor b)).toNat ≤ b.ram.limit
    rw [lowEnd_eq]
    exact Nat.le_trans (Nat.min_le_left ..) (Nat.le_of_lt p.top.1)
  refine ⟨⟨{ v.low with lower := lower,upper := upper },?_⟩,start,lo,hi,spare⟩
  rcases v.high with empty | ⟨sep,active⟩
  · exact .inl empty
  have cap : (remainingHigh b).limit.toNat ≤ b.ram.limit := by
    rw [hi]
    change (highEnd (layoutFor b)).toNat ≤ b.ram.limit
    rw [highEnd,BitVec.toNat_ofNat]
    apply Nat.le_trans (Nat.mod_le ..)
    split
    · exact Nat.le_refl _
    split
    · exact Nat.le_of_lt p.top.1
    exact Nat.zero_le _
  exact .inr ⟨sep,{ active with
    lower := Nat.le_trans lower (Nat.le_trans v.low.ordered sep)
    upper := cap }⟩

theorem Supply.pageSize : Cursors.Pages 4096 := by unfold Cursors.Pages; decide

theorem Supply.reserved (h : Supply b s r) (hit : (s.step 4096).1 = some a) :
    b.ram.contains a 4096 ∧ a.toNat % 4096 = 0 ∧ available r.free a 4096 :=
  (h.valid.step pageSize).1.reserved a hit

theorem Supply.next (h : Supply b s r) (hit : (s.step 4096).1 = some a) :
    Supply b (s.step 4096).2 (r.takeRange a 4096) := by
  obtain ⟨_,nextValid,progress⟩ := h.valid.step pageSize
  rw [hit] at nextValid
  exact ⟨nextValid,Nat.le_trans h.above progress.low,progress.lowEnd.trans h.low,
    progress.highEnd.trans h.high,h.spare.step hit⟩

theorem Supply.page (h : Supply b s r) (hit : (s.step 4096).1 = some a)
    (mapped : a.toNat + 4096 ≤ linearLimit) : Page b a := by
  obtain ⟨inside,aligned,_⟩ := h.reserved hit
  refine ⟨?_,inside.2,mapped,aligned⟩
  unfold Cursors.step at hit
  split at hit
  · cases Option.some.inj hit
    exact h.above
  split at hit
  · cases Option.some.inj hit
    rcases h.valid.high with ⟨_,empty⟩ | ⟨sep,_⟩
    · have fits := ‹s.high.tail.toNat + 4096 ≤ s.high.limit.toNat›
      rw [empty] at fits
      simp at fits
    exact Nat.le_trans h.above (Nat.le_trans h.valid.low.ordered sep)
  contradiction

open Iris Iris.BI
variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Supply.take (h : Supply b s r) (bank : b.ram.Within machine.ram)
    (hit : (s.step 4096).1 = some a) (real : BootImage) :
    real.pool r.free ⊢@{IProp GF}
      block a 4096 (fun j => real.byte (a.toNat + j)) ∗ real.pool (r.takeRange a 4096).free := by
  obtain ⟨inside,_,free⟩ := h.reserved hit
  have ram := bank.contains inside
  refine real.pool_bytes curCtx _ _ _ ram ?_ free (fun _ hp => hp)
  intro j hj
  rw [(BootImage.ram_offset ram j hj).2]

end M0.Runtime.Metadata.Borrow.Captured
