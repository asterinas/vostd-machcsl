import M0.Runtime.Kspace.Pool.Transfer.Spec

/-! Translate bounds on a single stack index into the concrete slot
obligations for any recursive level. Only the two small offset tables
are checked by reduction, independently of the recursion depth. -/
namespace M0.Runtime.Kspace.Pool.Transfer
open MachCSL M0.Early Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace Slots

def valid (v : PAddr) := legal v 8 imageBank = true ∧
  (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical v) 8 = true

theorem slot (d : Nat) (al : d % 8 = 0) (hi : d+8 ≤ initStackSize) :
    valid (Stack.addr d) ∧ (physical (Stack.addr d)).toNat = initStackPA.toNat + d := by
  obtain ⟨legal,hit,offset⟩ := Stack.slot d al hi
  have inc : Stack.localBank.Within imageBank := by constructor <;> decide +kernel
  refine ⟨⟨?_,hit⟩,?_⟩
  · simp only [Early.legal,Bool.and_eq_true,decide_eq_true_eq] at legal ⊢
    exact ⟨legal.1,inc.contains legal.2⟩
  change (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical (Stack.addr d)) 8 =
    true at hit
  simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at hit
  change (physical (Stack.addr d)).toNat - initStackPA.toNat = d at offset
  omega

def addr (d : Nat) (x : BitVec 5 × BitVec 12) := Stack.addr d + x.2.signExtend 64
def off (x : BitVec 5 × BitVec 12) := (x.2.signExtend 64).toNat
def first (d lo : Nat) := physical (Stack.addr d + BitVec.ofNat 64 lo)

structure Area (d lo len : Nat) (xs : Saves) : Prop where
  start : (first d lo).toNat = initStackPA.toNat + (d+lo)
  ready : (xs.map (addr d)).all (fun v => decide (legal v 8 imageBank = true ∧
    (Span.mk initStackPA initStackSize (fun _ => 0)).covers (physical v) 8 = true)) = true
  bounds : (xs.map (addr d)).all (fun v => decide ((first d lo).toNat ≤ (physical v).toNat ∧
    (physical v).toNat + 8 ≤ (first d lo).toNat + len)) = true
  apart : (xs.map (addr d)).Pairwise Borrow.disjoint

theorem area (d lo len : Nat) (xs : Saves) (al : d % 8 = 0)
    (hi : d+lo+len ≤ initStackSize) (min : 8 ≤ len) (align : lo % 8 = 0)
    (range : ∀ x ∈ xs, lo ≤ off x ∧ off x + 8 ≤ lo+len ∧ off x % 8 = 0)
    (pair : xs.Pairwise (fun x y => off y + 8 ≤ off x ∨ off x + 8 ≤ off y)) :
    Area d lo len xs := by
  have each (x) (hit : x ∈ xs) : valid (addr d x) ∧
      (physical (addr d x)).toNat = initStackPA.toNat + (d + off x) := by
    have bounds := range x hit
    have eq : addr d x = Stack.addr (d + off x) := by
      rw [← Stack.plus,off,BitVec.ofNat_toNat,BitVec.setWidth_eq]; rfl
    rw [eq]
    exact slot _ (by omega) (by omega)
  have start : (first d lo).toNat = initStackPA.toNat + (d + lo) := by
    rw [first,Stack.plus]
    exact (slot _ (by omega) (by omega)).2
  refine ⟨start,List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_,List.pairwise_map.mpr ?_⟩
  · intro v hv
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp hv
    exact decide_eq_true (each x hit).1
  · intro v hv
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp hv
    apply decide_eq_true
    rw [start,(each x hit).2]
    have r := range x hit
    omega
  apply pair.imp_of_mem
  intro x y hx hy order
  unfold Borrow.disjoint M0.apart
  rw [(each y hy).2,(each x hx).2]
  omega

end Slots
open Slots

structure FrameLayout (d : Nat) : Prop extends Slots (Stack.addr d) where
  position : frame (Stack.addr d) = Stack.addr (d-64)
  start : (base (Stack.addr d)).toNat = initStackPA.toNat + (d-64) + 8
  scratch : legal (frame (Stack.addr d)) 8 imageBank = true
  covered : (Span.mk initStackPA initStackSize (fun _ => 0)).covers
    (physical (frame (Stack.addr d))) 8 = true
  low : (physical (frame (Stack.addr d))).toNat = initStackPA.toNat + (d-64)

theorem frameLayout (d : Nat) (al : d % 8 = 0) (hi : d ≤ initStackSize) (lo : 64 ≤ d) :
    FrameLayout d := by
  have own := area (d-64) 8 56 slots (by omega) (by omega) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have here : frame (Stack.addr d) = Stack.addr (d-64) := Stack.minus lo
  have scratch := slot (d-64) (by omega) (by omega)
  refine ⟨?_,here,?_,?_,?_,?_⟩
  · constructor <;> unfold places <;> try unfold base
    all_goals rw [here]
    · exact own.ready
    · exact own.bounds
    exact own.apart
  · rw [base,here, Nat.add_assoc]
    exact own.start
  · rw [here]; exact scratch.1.1
  · rw [here]; exact scratch.1.2
  rw [here]; exact scratch.2

theorem allocationLayout (d : Nat) (al : d % 8 = 0) (hi : d+192 ≤ initStackSize) :
    Callee.Frame.Layout Miss.Frame.frameSize (Stack.addr d) ∧
    (Callee.Frame.first Miss.Frame.frameSize (Stack.addr d)).toNat = initStackPA.toNat + (d+88) := by
  have global := area d 88 104 (Callee.Frame.slots Miss.Frame.frameSize) al (by omega)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨⟨global.ready,global.bounds,global.apart⟩,global.start⟩

theorem layout (d : Nat) (al : d % 8 = 0) (hi : d+256 ≤ initStackSize) :
    Layout (Stack.addr (d+256)) := by
  have own := frameLayout (d+256) (by omega) hi (by omega)
  obtain ⟨global,start⟩ := allocationLayout d al (by omega)
  have here : frame (Stack.addr (d+256)) = Stack.addr (d+192) := by
    change Stack.addr (d+256) + (-BitVec.ofNat 64 64) = _
    rw [Stack.minus (by omega),show d+256-64 = d+192 by omega]
  have parent : allocSP (Stack.addr (d+256)) = Stack.addr d := by
    rw [allocSP,here]
    change Stack.addr (d+192) + (-BitVec.ofNat 64 192) = _
    rw [Stack.minus (by omega),Nat.add_sub_cancel]
  refine ⟨own.toSlots,?_,?_,?_,?_⟩
  · rw [parent]; exact global
  · rw [allocBase,parent,start]; omega
  · rw [allocBase,parent,start,own.start]; omega
  rw [own.start]; omega

theorem layouts {sp : PAddr} {d n : Nat} (stack : sp = Stack.addr d) (al : d % 8 = 0)
    (hi : d ≤ initStackSize) (room : 64*n + 192 ≤ d) : ∀ j < n, Layout (down sp j) := by
  intro j hj
  rw [stack,down,Stack.minus (by omega),show d - 64*j = (d - 64*j - 256) + 256 by omega]
  exact layout _ (by omega) (by omega)

end M0.Runtime.Kspace.Pool.Transfer
