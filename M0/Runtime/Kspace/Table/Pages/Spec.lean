import M0.Runtime.Kspace.Cache.Request.Link
import M0.Runtime.Kspace.Table.Claim.Memory
import M0.Runtime.Kspace.Cache.Batch.Partition

/-! Repeated table allocations keep the published tracking limits and
the unused descriptors of all remaining cache entries. Physical page
ownership is accounted for separately by the free RAM resource. -/
namespace M0.Runtime.Kspace.Table
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}

structure Pages (b : BootConfig) (m : Memory) (xs : List PAddr) (old : PAddr) : Prop where
  funded : xs.length * 4096 ≤ old.toNat
  stock : Cache.Request.Stock m xs old
  bounds : Track.Published (Track.region b) m
  cells : ∀ a ∈ xs, Slot.Frame b a ∧ Slot.Cell b m a
  slots : ∀ i, Has m (physical (Cache.pageVA KA.frameCache i)) 8

namespace Pages

def Separate (p : PAddr) (k : Nat) :=
  Cache.Request.Separate p k ∧ apart p k trackingStartPA 8 ∧ apart p k trackingPA 8

instance (p : PAddr) (k : Nat) : Decidable (Separate p k) := by
  unfold Separate
  infer_instance

theorem before {q : PAddr} {k} (low : q.toNat + k ≤ initRoPA.toNat) : Separate q k :=
  ⟨Cache.Request.Separate.below low,.inl (Nat.le_trans low (by decide +kernel)),
    .inl (Nat.le_trans low (by decide +kernel))⟩

theorem after {q : PAddr} {k} (high : Input.Tail.apPA.toNat ≤ q.toNat) : Separate q k :=
  ⟨Cache.Request.Separate.above high,.inr (Nat.le_trans (by decide +kernel) high),
    .inr (Nat.le_trans (by decide +kernel) high)⟩

theorem keep {q : PAddr} {k} (h : Pages b m xs old) (write : Writes m n q k)
    (sep : Separate q k)
    (safe : ∀ a ∈ xs, Lists.Copy b m n a) : Pages b n xs old :=
  ⟨h.funded,h.stock.keep write sep.1,⟨write.keep h.bounds.beginAt sep.2.1,
    write.keep h.bounds.endAt sep.2.2⟩,fun a ha =>
      ⟨(h.cells a ha).1,Lists.Copy.cell (safe a ha) (h.cells a ha).2⟩,
    fun i => write.has (h.slots i)⟩

theorem lower {q : PAddr} {k} (h : Pages b m xs old) (p : Plan b)
    (write : Writes m n q k) (sep : Separate q k) (low : q.toNat + k ≤ Input.Tail.apPA.toNat) :
    Pages b n xs old :=
  h.keep write sep fun a ha => Lists.Copy.via p (h.cells a ha).1 write low

theorem stack {q : PAddr} {k} (h : Pages b m xs old) (p : Plan b)
    (write : Writes m n q k) (low : q.toNat + k ≤ initRoPA.toNat) : Pages b n xs old :=
  h.lower p write (before low) (Nat.le_trans low (by decide +kernel))

theorem descriptor {q : PAddr} {k} (h : Pages b m xs old) (p : Plan b)
    (frame : Slot.Frame b z) (apart : z ∉ xs) (write : Writes m n q k)
    (start : (Slot.pa b z 0).toNat ≤ q.toNat)
    (stop : q.toNat + k ≤ (Slot.pa b z 0).toNat + 64) : Pages b n xs old := by
  refine h.keep write (after (Nat.le_trans (frame.afterDataAt p 0 (by decide)) start)) ?_
  intro a ha j v word hj
  have f := (h.cells a ha).1
  have neq : z.toNat ≠ a.toNat := fun eq => apart ((BitVec.eq_of_toNat_eq eq).symm ▸ ha)
  have here := (frame.position p).1
  have there := (f.position p).1
  apply write.keep word
  unfold M0.apart
  rw [frame.pa_eq p 0 (by decide)] at start stop
  rw [f.pa_eq p j hj]
  omega

end Pages
end M0.Runtime.Kspace.Table
