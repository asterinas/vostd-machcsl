import M0.Runtime.Kspace.Pool.Divide.Lookup
import M0.Runtime.FrameAllocator.Enlist.Proof

/-! The emitted LR/SC loop claims the right half's previously unused
descriptor. The field writes agree byte for byte with the existing
initial insertion proof, despite different register assignments. -/
namespace M0.Runtime.Kspace.Pool.Divide.ClaimRight
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Split (Registers Layout Interior right distribute dst spill Keeps)
open Detach (Target)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

structure Ready (b : BootConfig) (s : State) (x : PAddr) (i : Nat) : Prop where
  cursor : s.regs.get 10 = Unused.cursor x
  addr : s.regs.get 12 = Slot.va x 5
  minusOne : s.regs.get 21 = -1
  table : s.regs.get 24 = Enlist.table
  ref : s.regs.get 25 = -2
  rank : s.regs.get 27 = BitVec.ofNat 64 i
  frame : Slot.Frame b x
  cell : Slot.Cell b s.mem x

structure Post (b : BootConfig) (s t : State) (x : PAddr) (i : Nat) : Prop where
  keeps : ∀ j : BitVec 5, j ≠ 11 → j ≠ 13 → t.regs.get j = s.regs.get j
  owned : Enlist.Owned b t.mem x i
  writes : Writes s.mem t.mem (Slot.pa b x 0) 56

variable {base : PAddr} {cap : Nat} {b : BootConfig} {s t : State} {a x sp : PAddr} {req i : Nat} {model : Model}

theorem ready (p : Plan b) (h : Loop b s a sp req (i+1) model base cap)
    (loc : Located b s t a sp i) : Ready b t (right a i) i := by
  have frame := (h.interior.half h.bound (Nat.lt_succ_self _)).frame
  have cell := h.interior.rightCell h.bound (Nat.lt_succ_self _)
  have diff := h.interior.right_ne h.bound (Nat.lt_succ_self _)
  refine ⟨loc.cursor,loc.addr,(loc.keeps 21 (by decide)).trans h.unused,
    (loc.keeps 24 (by decide)).trans h.method,(loc.keeps 25 (by decide)).trans h.ref,
    loc.rank,frame,Lists.Copy.cell ?_ cell⟩
  intro j y old hj
  have away := PushFront.distinct p h.interior.frame frame diff j hj
  have pos := h.interior.frame.pa_eq p 2 (by decide)
  have zero := h.interior.frame.pa_eq p 0 (by decide)
  have high := frame.afterDataAt p j hj
  apply loc.writes.keep _ (.inl (Nat.le_trans h.layout.above (Nat.le_trans (by decide +kernel) high)))
  exact other old (by unfold apart at away ⊢; omega) _

def result (b : BootConfig) (s : State) (x : PAddr) (i : Nat) : State :=
  ⟨(s.regs.set 11 (-1)).set 13 0,(Enlist.done b s x i).mem⟩

theorem post (p : Plan b) (h : Ready b s x i) : Post b s (result b s x i) x i := by
  let u := (((s.set 9 (Unused.cursor x)).set 11 (Slot.va x 5)).set 12 (-1)).set 18 (BitVec.ofNat 64 i)
  have common := Enlist.post p (s := u) (lo := x) (k := i) ⟨h.frame,h.cell,rfl,rfl,rfl,rfl⟩
  refine ⟨?_,common.owned,common.writes⟩
  intro j n11 n13
  simp only [result,RegMap.get,RegMap.set,ite_eq_right n11,ite_eq_right n13]

theorem run (src : Target) [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (p : Plan b) (access : Mapped.Access cpu cfg K)
    (dyn : ∀ j, j < 8 → Claim.Dynamic cpu cfg K (Slot.va x j) (Slot.pa b x j))
    (h : Ready b s x i) :
    ∃ t, Binary.path phys K cpu cfg (claimPC src) (s.own cpu) (claimRows src) (labelPC src) (t.own cpu) ∧
      Post b s t x i := by
  have cas := (claim src).machine (s := s) cpu hc access (dyn 5 (by decide))
    (by cases src <;> exact h.addr) (by cases src <;> exact h.minusOne) h.cell.unused
  let q := Enlist.write b x 5 0 ((s.set 11 (-1)).set 13 0)
  let u := Enlist.write b x 0 0 q
  let v := Enlist.write b x 1 0 u
  let w := Enlist.write b x 2 (BitVec.ofNat 64 i) v
  let y := Enlist.write b x 6 Enlist.table w
  have first := Fill.store cpu hc access (s := q) (dyn 0 (by decide)) (firstPC src) (firstRow src)
    10 0 0 0 (by exact congrArg (· + 0) h.cursor) rfl ((h.cell.side.has 0).put _ _ _)
    (by cases src <;> rfl) (by cases src <;> decide +kernel)
  have second := Fill.store cpu hc access (s := u) (dyn 1 (by decide)) (secondPC src) (secondRow src)
    10 0 8 0 (congrArg (· + 8) h.cursor) rfl (((h.cell.side.has 1).put _ _ _).put _ _ _)
    (by cases src <;> rfl) (by cases src <;> decide +kernel)
  have rank := Fill.store cpu hc access (s := v) (dyn 2 (by decide)) (rankPC src) (rankRow src)
    10 27 16 (BitVec.ofNat 64 i) (congrArg (· + 16) h.cursor) h.rank
    ((((h.cell.side.has 2).put _ _ _).put _ _ _).put _ _ _)
    (by cases src <;> rfl) (by cases src <;> decide +kernel)
  have table := Fill.store cpu hc access (s := w) (dyn 6 (by decide)) (tablePC src) (tableRow src)
    10 24 48 Enlist.table (congrArg (· + 48) h.cursor) h.table
    ((((h.cell.vtable.put _ _ _).put _ _ _).put _ _ _).put _ _ _)
    (by cases src <;> rfl) (by cases src <;> decide +kernel)
  have slot : Has s.mem (Slot.pa b x 5) 8 := ⟨_,h.cell.unused⟩
  have count := Fill.store cpu hc access (s := y) (dyn 5 (by decide)) (publishPC src) (publishRow src)
    10 25 40 (-2) (congrArg (· + 40) h.cursor) h.ref
    (((((slot.put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _)
    (by cases src <;> rfl) (by cases src <;> decide +kernel)
  cases src <;> exact ⟨_,cas.append ((((first.append second).append rank).append table).append count),post p h⟩

end M0.Runtime.Kspace.Pool.Divide.ClaimRight
