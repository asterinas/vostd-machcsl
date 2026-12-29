import M0.Runtime.Metadata.Caller
import M0.Runtime.Metadata.Borrow.Slot.Initial
import M0.Runtime.Metadata.Borrow.Captured.Advance
import M0.Runtime.Metadata.Borrow.Resume.Link
import M0.Runtime.Metadata.Borrow.Leave.Spec
import M0.Runtime.Metadata.Snapshot.Spec

/-! The descriptor span is part of the live memory state. Follow
the actual writes from initialization through the borrow, mapping
loop, unlock, interval publication and allocator snapshot. -/
namespace M0.Runtime.Metadata.Borrow.Slot
open MachCSL M0.Early Allocation
open Report (Word)
open private slots from M0.Runtime.Metadata.Borrow.Entry

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {b : BootConfig} {m t : Memory} {a x : PAddr} {k : Nat}

theorem Fresh.keep (fresh : Fresh b m) (p : Plan b) (writes : Writes m t x k)
    (lo : x.toNat + k ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Fresh b t :=
  fun a h => (fresh a h).keep writes (h.below p lo)

/-- Only the borrower's stack frame, preemption counter, lock and tag,
tracking bounds and allocator fields can be written. The translation
token accounts for the separate page-table writes. -/
def Stable (a : PAddr) (k : Nat) : Prop :=
  apart 0 Caller.first.toNat a k ∧ apart preemptPA 4 a k ∧
  apart Acquire.lockPA 24 a k ∧ apart trackingStartPA 8 a k ∧ apart trackingPA 8 a k ∧
  apart Report.alloc 64 a k

instance (a : PAddr) (k : Nat) : Decidable (Stable a k) := by unfold Stable; infer_instance

structure Retained (m t : Memory) : Prop extends Shape m t where
  outside : ∀ {a k v}, Word m a k v → Stable a k → Word t a k v

theorem Retained.keep {v : BitVec (8*k)} (h : Retained m t) (old : Word m a k v)
    (hi : apart 0 Report.info.toNat a k ∨
      Caller.first.toNat ≤ a.toNat ∧ a.toNat + k ≤ initRoPA.toNat + initRoSize) :
    Word t a k v := by
  have below {p : PAddr} {len : Nat}
      (inside : initRoPA.toNat + initRoSize ≤ p.toNat ∧ p.toNat+len ≤ Report.info.toNat :=
        by decide +kernel) : apart p len a k := by
    have zero : (0 : PAddr).toNat = 0 := rfl
    unfold apart at *
    omega
  refine h.outside old ⟨?_,below,below,below,below,below⟩
  have bound : Caller.first.toNat ≤ Report.info.toNat := by decide +kernel
  have zero : (0 : PAddr).toNat = 0 := rfl
  unfold apart at *
  omega

theorem Retained.below (h : Retained m t) : Writes m t 0 Report.info.toNat :=
  ⟨h.toShape,fun old up => h.keep old (.inl up)⟩

theorem Retained.trans {u : Memory} (h : Retained m t) (g : Retained t u) : Retained m u :=
  ⟨h.toShape.trans g.toShape,fun old free => g.outside (h.outside old free) free⟩

private def allowed (x : PAddr) (n : Nat) :=
  x.toNat+n ≤ Caller.first.toNat ∨
  preemptPA.toNat ≤ x.toNat ∧ x.toNat+n ≤ preemptPA.toNat+4 ∨
  Acquire.lockPA.toNat ≤ x.toNat ∧ x.toNat+n ≤ Acquire.lockPA.toNat+24 ∨
  trackingStartPA.toNat ≤ x.toNat ∧ x.toNat+n ≤ trackingStartPA.toNat+8 ∨
  trackingPA.toNat ≤ x.toNat ∧ x.toNat+n ≤ trackingPA.toNat+8 ∨
  Report.alloc.toNat ≤ x.toNat ∧ x.toNat+n ≤ Report.alloc.toNat+64

private instance (x : PAddr) (n : Nat) : Decidable (allowed x n) := by unfold allowed; infer_instance

private theorem earlier {x : PAddr} {n : Nat} (hi : Stable a k)
    (lo : allowed x n := by decide +kernel) : apart x n a k := by
  have zero : (0 : PAddr).toNat = 0 := rfl
  unfold Stable allowed apart at *
  omega

private theorem restrict {n : Nat} (writes : Writes m t x n)
    (ok : allowed x n := by decide +kernel) : Retained m t :=
  ⟨writes.toShape,fun old free => writes.keep old (earlier free ok)⟩

variable {origin s u v w y x₀ t₀ z q out last final : State} {n : BitVec 32} {xs : Bytes}

theorem untilPublish (base : bootGP origin.regs)
    (done : Descriptor.Done b origin xs s) (called : Borrow.Post s u)
    (updated : Guard.Post n u v) (locked : Acquire.Post v w) (root : Root.Post w y)
    (walk : Writeback.Post y x₀) (published : Publish.Post x₀ t₀ KA.rootPageTable) :
    Retained s.mem t₀.mem := by
  have gp : bootGP u.regs := by
    unfold bootGP
    rw [called.regs]
    exact done.gp.trans base
  have after := Captured.preserved gp updated locked root walk published
  have low : slots.all (fun sp => decide (allowed (physical sp) 8)) = true :=
    by decide +kernel
  refine ⟨called.shape.trans after.toShape,?_⟩
  intro a k value old hi
  refine after.keep (called.offFrame done.stack old ?_) ⟨earlier hi,earlier hi,earlier hi,earlier hi⟩
  apply List.all_eq_true.mpr
  intro sp mem
  exact decide_eq_true (earlier hi (of_decide_eq_true (List.all_eq_true.mp low _ mem)))

theorem inMapper (wrote : Captured.FrameWrites m t) : Retained m t :=
  ⟨wrote.shape,fun old hi => wrote.keep old (earlier hi) (earlier hi) (earlier hi)⟩

theorem untilSnapshot {d : Track.Region} {arena : Pools.Arena} {low high : PAddr}
    (base : bootGP origin.regs)
    (done : Descriptor.Done b origin xs s) (called : Borrow.Post s u)
    (updated : Guard.Post n u v) (locked : Acquire.Post v w) (root : Root.Post w y)
    (walk : Writeback.Post y x₀) (published : Publish.Post x₀ t₀ KA.rootPageTable)
    (args : Captured.Args b t₀) (resumed : Resume.Post b t₀ z)
    (wrote : Captured.FrameWrites z.mem q.mem) (left : Leave.Post s.regs n q out)
    (track : Track.Post out last d) (snapshot : Snapshot.Post last final arena low high) :
    Retained s.mem final.mem := by
  have first := untilPublish base done called updated locked root walk published
  have mapped := (first.trans (restrict (resumed.footprint args))).trans (inMapper wrote)
  obtain ⟨_,release,dec⟩ := left.trace
  obtain ⟨_,_,lo,hi,save⟩ := track.trace
  obtain ⟨_,_,acquire,spill,unlock⟩ := snapshot.trace
  have released := (mapped.trans (restrict release)).trans (restrict dec)
  have saved := (released.trans (restrict lo)).trans (restrict hi)
  exact (((saved.trans (restrict save)).trans (restrict acquire)).trans (restrict spill)).trans (restrict unlock)

end M0.Runtime.Metadata.Borrow.Slot
