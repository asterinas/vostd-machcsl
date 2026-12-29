import M0.Runtime.Metadata.Scan.Candidates
import M0.Runtime.Metadata.SegmentKind
import M0.Runtime.Metadata.Construct.Arithmetic

/-! The reverse EARLY_INFO walk visits two reservations and, when
the first metadata page starts below RAM, an additional clipped
prefix. The descriptor allocation itself is claimed last. -/
namespace M0.Runtime.Metadata.Mark
open MachCSL FrameMeta Allocation Borrow M0.Regions.Normalize
open Scan (Interval metadata)

inductive Kind where
  | dtb
  | kernel
  | unknown
  | descriptors
  deriving DecidableEq

def Kind.segment : Kind → SegmentKind
  | .dtb => .unusable
  | .kernel => .kernel
  | .unknown => .reserved
  | .descriptors => .metaPage

def interval (b : BootConfig) : Kind → Interval
  | .dtb => ⟨BitVec.ofNat 64 (layoutFor b).dtbStart,BitVec.ofNat 64 (layoutFor b).dtbEnd⟩
  | .kernel => ⟨BitVec.ofNat 64 (layoutFor b).kernelStart,Allocation.table b⟩
  | .unknown => ⟨trackedStart b,b.base⟩
  | .descriptors => metadata b

def enabled (b : BootConfig) (k : Kind) := k = .unknown → trackedStart b < b.base

variable {b : BootConfig} {k : Kind}

theorem tracked (p : Plan b) : (trackedStart b).toNat = trackedBase b.ram := by
  have bound := Nat.lt_of_le_of_lt (trackedBounds b.ram).1
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ b.ram.size) p.valid.top)
  exact Nat.mod_eq_of_lt bound

theorem positions (p : Plan b) :
    (interval b .unknown).hi.toNat = (layoutFor b).ram.base ∧
    (interval b .kernel).lo.toNat = (layoutFor b).kernelStart ∧
    (interval b .kernel).hi.toNat = (layoutFor b).kernelEnd ∧
    (interval b .dtb).lo.toNat = (layoutFor b).dtbStart ∧
    (interval b .dtb).hi.toNat = (layoutFor b).dtbEnd := by
  have dtb := Nat.lt_trans p.layout.after p.layout.top
  have start := Nat.lt_trans p.layout.blob dtb
  have kernel := Nat.lt_trans p.layout.kernel (Nat.lt_trans p.layout.gap start)
  exact ⟨(endpoints p.valid).1,Nat.mod_eq_of_lt kernel,p.base,Nat.mod_eq_of_lt start,
    Nat.mod_eq_of_lt dtb⟩

theorem bounds (p : Plan b) (k : Kind) : Scan.Bounds b (interval b k) := by
  obtain ⟨base,ks,ke,ds,de⟩ := positions p
  have bot : (trackedStart b).toNat ≤ (layoutFor b).ram.base :=
    Nat.le_trans (Nat.le_of_eq (tracked p)) (trackedBounds b.ram).1
  have align : (trackedStart b).toNat % 4096 = 0 := by
    rw [tracked p]
    have := (trackedBounds b.ram).2.2
    omega
  have top : b.limit.toNat = (layoutFor b).ram.limit := (endpoints p.valid).2
  obtain ⟨_,a,c,d,e,f,_,u,v,w,x,y,_⟩ := p.layout
  cases k with
  | unknown => exact ⟨Nat.le_refl _,by rw [BitVec.le_def,base]; omega,align,base ▸ u⟩
  | dtb =>
    constructor
    all_goals simp only [BitVec.le_def,ds,de]; omega
  | kernel =>
    constructor
    all_goals simp only [BitVec.le_def,ks,ke]; omega
  | descriptors =>
    obtain ⟨lo,hi⟩ := (Captured.descriptorRegion p).inside
    have aligned := (Captured.descriptorRegion p).aligned
    refine ⟨Nat.le_trans bot lo,?_,aligned,?_⟩
    · change (Track.region b).stop.toNat ≤ b.limit.toNat
      rw [Scan.stop_eq p,(endpoints p.valid).2]
      exact hi
    change (Track.region b).stop.toNat % 4096 = 0
    rw [Scan.stop_eq p,bytesFor]
    omega

theorem span (p : Plan b) (active : enabled b k) : Construct.SpanOK b (interval b k) := by
  obtain ⟨_,ks,ke,ds,de⟩ := positions p
  refine ⟨bounds p k,?_⟩
  cases k with
  | unknown => exact active rfl
  | dtb => rw [BitVec.lt_def,ds,de]; exact p.layout.blob
  | kernel => rw [BitVec.lt_def,ks,ke]; exact p.layout.kernel
  | descriptors => exact Scan.ordered p

end M0.Runtime.Metadata.Mark
