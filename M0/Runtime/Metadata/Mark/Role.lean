import M0.Runtime.Metadata.Mark.Separate
import M0.Runtime.Metadata.SegmentKind

/-! Classify a tracked physical frame by its use in early boot.
A cursor prefix includes the descriptor pages, whose own role takes
precedence. For an unclaimed frame the geometric result covers the
entire page, including the last byte, in the advertised RAM bank. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL Allocation Borrow Pools FrameMeta M0.Regions.Normalize
open Scan (Interval metadata model)
open Cursors (afterMetadata)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

local instance (x : Interval) (a : PAddr) : Decidable (x.contains a) := by
  unfold Interval.contains
  infer_instance

local instance (b : BootConfig) (c : Cursors) (a : PAddr) : Decidable (consumed b c a) := by
  unfold consumed
  infer_instance

def role (b : BootConfig) (c : Cursors) (a : PAddr) : Option SegmentKind :=
  if (metadata b).contains a then some .metaPage
  else if consumed b c a then some .early
  else if (interval b .dtb).contains a then some .unusable
  else if (interval b .kernel).contains a then some .kernel
  else if (interval b .unknown).contains a then some .reserved
  else none

def clearPage (x : Interval) (a : PAddr) :=
  x.hi ≤ x.lo ∨ x.hi ≤ a ∨ a.toNat + 4096 ≤ x.lo.toNat

structure Unclaimed (b : BootConfig) (c : Cursors) (a : PAddr) : Prop where
  ram : b.ram.contains a 4096
  kernel : clearPage (interval b .kernel) a
  dtb : clearPage (interval b .dtb) a
  low : clearPage ((model b c).used .low) a
  high : clearPage ((model b c).used .high) a

variable {b : BootConfig} {c : Cursors} {r : FreeRAM} {a : PAddr} {n : Nat}

theorem separated {x : Interval} (aligned : a.toNat % 4096 = 0)
    (first : x.nonempty = true → x.lo.toNat % 4096 = 0) :
    clearPage x a ↔ ¬x.contains a := by
  simp only [Interval.nonempty,BitVec.ult_eq_decide,decide_eq_true_eq] at first
  simp only [clearPage,Interval.contains,BitVec.le_def,BitVec.lt_def]
  by_cases lt : x.lo.toNat < x.hi.toNat
  · have := first lt
    omega
  omega

theorem role_unused (p : Plan b) (supply : Captured.Supply b c r)
    (pages : Cursors.Progress (afterMetadata b) c n) (f : Slot.Frame b a) :
    role b c a = none ↔ Unclaimed b c a := by
  have kernels := separated f.aligned (x := interval b .kernel) (fun _ => (bounds p .kernel).loAligned)
  have blobs := separated f.aligned (x := interval b .dtb) (fun _ => (bounds p .dtb).loAligned)
  have pools (k : Scan.Pool) := separated f.aligned (x := (model b c).used k)
    (fun active => (Scan.usedBounds p supply k active).loAligned)
  have inRAM : b.ram.contains a 4096 ↔ ¬(interval b .unknown).contains a := by
    have low : (trackedStart b).toNat ≤ a.toNat := f.lower
    have top : a.toNat < b.ram.limit := Nat.lt_of_lt_of_eq f.upper (endpoints p.valid).2
    have last : b.ram.limit % 4096 = 0 := p.layout.topPage
    have align := f.aligned
    simp only [RamBank.contains,interval,Interval.contains,BitVec.le_def,BitVec.lt_def,
      (endpoints p.valid).1]
    omega
  constructor
  · intro h
    unfold role at h
    split at h
    · contradiction
    split at h
    · contradiction
    next away =>
      have low := fun hit => away (Or.inl hit)
      have high := fun hit => away (Or.inr hit)
      split at h
      · contradiction
      split at h
      · contradiction
      split at h
      · contradiction
      exact ⟨inRAM.mpr (by assumption),kernels.mpr (by assumption),blobs.mpr (by assumption),
        (pools .low).mpr low,(pools .high).mpr high⟩
  intro h
  have out : ¬consumed b c a := fun hit =>
    hit.elim ((pools .low).mp h.low) ((pools .high).mp h.high)
  have descriptor : ¬(metadata b).contains a := fun hit => out (descriptorsUsed p pages hit)
  rw [role,ite_eq_right descriptor,ite_eq_right out,ite_eq_right (blobs.mp h.dtb),
    ite_eq_right (kernels.mp h.kernel),ite_eq_right (inRAM.mp h.ram)]

theorem role_early (p : Plan b) (supply : Captured.Supply b c r)
    (pages : Cursors.Progress (afterMetadata b) c n) :
    role b c a = some .early ↔
      (Scan.apUsed b).contains a ∨ (Scan.added b c .low).contains a ∨
        (Scan.added b c .high).contains a := by
  rw [← Scan.candidates p supply pages,(model b c).coverage]
  change role b c a = some .early ↔ consumed b c a ∧ ¬ (metadata b).contains a
  unfold role
  split
  · next hit => simp [hit]
  next off =>
    split
    · next used => simp [off,used]
    next out =>
      simp [out]
      split
      · decide
      split
      · decide
      split <;> decide

end M0.Runtime.Metadata.Mark
