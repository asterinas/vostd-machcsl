import M0.DeviceTree.CPU.Boot

/-! Preserve arbitrary reads of the ELF constants across CPU enumeration,
allocation, page copies, metadata construction and the log call. -/
namespace M0.Runtime
open MachCSL LeanRV64D M0.Early M0.Mapped Reloc

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def constants (img : Image) : Span := ⟨initRoPA,initRoSize,roBytes img⟩

def ReadOnly (img : Image) (m : Memory) : Prop :=
  ∀ {a : PAddr} {n : Nat}, (constants img).covers a n = true →
    Report.Word m a n ((constants img).read a n)

namespace ReadOnly

variable {img : Image} {m t : Memory} {a : PAddr} {n : Nat}

theorem simulate (h : ReadOnly img m) (R : Simulation) (rel : R.rel m t) : ReadOnly img t :=
  fun {_ _} hit => R.word rel (h hit)

private theorem clear (hit : (constants img).covers a n = true) :
    initRoPA.toNat ≤ a.toNat ∧ a.toNat + n ≤ initRoPA.toNat + initRoSize := by
  exact View.inside_iff.mpr hit

theorem stack (hit : (constants img).covers a n = true) (xs : Bytes) :
    (Span.mk initStackPA initStackSize xs).covers a n ≠ true := by
  have gap : initStackPA.toNat + initStackSize < initRoPA.toNat := by decide +kernel
  have lo := (clear hit).1
  rw [ne_eq,← View.inside_iff]
  simp only [View.Interval.inside,View.area]
  omega

theorem published {pa : PAddr} {dt : File} (top : Input.Tail.apPA.toNat ≤ pa.toNat)
    (h : Node.PublishedFrom pa dt m img) (xs : Bytes) :
    ReadOnly img (Node.Cpus.memory xs (Node.blob pa dt :: m)) := by
  obtain ⟨rest,rfl⟩ := h
  intro a n hit
  have outside : (Node.blob pa dt).covers a n ≠ true := by
    have gap : initRoPA.toNat + initRoSize < Input.Tail.apPA.toNat := by decide +kernel
    have hi := (clear hit).2
    rw [ne_eq,← View.inside_iff]
    simp only [View.Interval.inside,View.area,Node.blob]
    omega
  exact (Allocation.cons_word (stack hit xs)).mpr ((Allocation.cons_word outside).mpr
    ((Allocation.head_word hit).mpr rfl))

theorem newStack {xs : Bytes} (h : ReadOnly img (Node.Cpus.memory xs m)) (ys : Bytes) :
    ReadOnly img (Node.Cpus.memory ys m) := by
  intro a n hit
  exact (Allocation.cons_word (stack hit ys)).mpr
    ((Allocation.cons_word (stack hit xs)).mp (h hit))

theorem stable (hit : (constants img).covers a n = true) :
    Allocation.Stable a n ∧ Metadata.untouched a n := by
  have ok : Allocation.Stable initRoPA initRoSize := by decide +kernel
  have safe : Metadata.untouched initRoPA initRoSize := by decide +kernel
  obtain ⟨lo,hi⟩ := clear hit
  constructor
  · have sub {b : PAddr} {k : Nat} (h : apart b k initRoPA initRoSize) : apart b k a n := by
      unfold apart at *
      omega
    obtain ⟨last,u,v,w,x,y,z,q⟩ := ok
    exact ⟨Nat.le_trans hi last,sub u,sub v,sub w,sub x,sub y,sub z,sub q⟩
  intro p mem
  have h := safe p mem
  simp only [View.Interval.apart] at h ⊢
  omega

end ReadOnly

end M0.Runtime
