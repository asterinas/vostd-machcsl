import M0.Code.Advance
import M0.Runtime.FrameAllocator.Iterator.Stable
import M0.Runtime.Metadata.StackStores
import M0.Runtime.Metadata.Steps

/-! The third exclusion contains no frames. Both ways of reaching
it keep the current high piece intact and produce an empty successor.
Keep a precise footprint so that all three cursors can be resumed. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow
open Scan (Interval Side)
open Take (stack)
open PadIntegral (move branch literal Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1550000

private def sendOps := rv_ops% send
private def backOps := rv_ops% backup
private def padOps := rv_ops% pad
private def storeOps := rv_ops% writeThird

structure Unpadded (n j : Nat) (p : Pair) (d : Interval) (k l : Side) (s : State) : Prop
    extends Stable n j p d s where
  outer : s.regs.get 23 = k.index
  buffered : Buffered s.mem (stack+216) (nested p d k)
  rightLo : s.regs.get 26 = (nested p d k).right.lo
  rightHi : s.regs.get 27 = (nested p d k).right.hi
  index : s.regs.get 21 = l.index
  start : s.regs.get 16 = (piece p d ⟨k,l⟩).lo
  stop : s.regs.get 17 = (piece p d ⟨k,l⟩).hi

variable {n j : Nat} {s : State} {p : Pair} {d : Interval} {i : Option Side} {k l : Side}

theorem unpack (h : Selected n j p d k l i s) :
    ∃ t, Route (send ++ backup) (chosenPC i l) s pushPC t ∧
      Unpadded n j p d k l t ∧ t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  have idx := h.index
  have lo := h.start
  have hi := h.stop
  unfold chosenPC
  split
  · rename_i back
    rw [ite_eq_left back] at idx lo hi
    let x := piece p d ⟨k,l⟩
    let t := State.mk ((s.regs.set 16 x.lo).set 17 x.hi) s.mem
    have cmp : bcond .BLTU (s.regs.get 13) (s.regs.get 14) = false := by
      rw [h.emptyLo,h.emptyHi]; rfl
    refine ⟨t,Route.right send (Route.exactRun ?_),⟨h.toStable.replace t h.stored,h.outer,
      h.buffered,h.rightLo,h.rightHi,idx,rfl,rfl⟩,rfl,rfl⟩
    apply Instruction.link (ops := backOps) (by kernel_rfl)
    unfold backOps
    erw [move x.lo lo,move x.hi (by exact hi),
      branch (dest := (rv_next% sendPC [2])) false (by decide +kernel) (by exact cmp) (by kernel_rfl)]
    rfl
  rename_i front
  rw [ite_eq_right front] at idx lo hi
  let t := State.mk (s.regs.set 21 l.index) s.mem
  have cmp : bcond .BGEU (s.regs.get 13) (s.regs.get 14) = true := by
    rw [h.emptyLo,h.emptyHi]; rfl
  refine ⟨t,(Route.exactRun ?_).left backup,⟨h.toStable.replace t h.stored,h.outer,
    h.buffered,h.rightLo,h.rightHi,rfl,lo,hi⟩,rfl,rfl⟩
  apply Instruction.link (ops := sendOps) (by kernel_rfl)
  unfold sendOps
  erw [move l.index idx,
    branch (dest := pushPC) true (by decide +kernel) (by exact cmp) (by kernel_rfl)]
  rfl

def output (x : Interval) : Stores :=
  [(stack+104,x.lo),(stack+112,x.hi),(stack+24,0),(stack+120,0),(stack+16,0),(stack+128,0)]

def pushed (s : State) (x : Interval) : State :=
  ⟨((s.regs.set 22 0).set 8 0).set 15 0,install s.mem (output x)⟩

structure Output (n j : Nat) (p : Pair) (d : Interval) (k l : Side) (s : State) : Prop
    extends Unpadded n j p d k l s where
  fresh : s.regs.get 15 = 0
  first : Read imageBank s.mem (stack+104) 8 (piece p d ⟨k,l⟩).lo
  last : Read imageBank s.mem (stack+112) 8 (piece p d ⟨k,l⟩).hi
  nextLo : Read imageBank s.mem (stack+120) 8 0
  nextHi : Read imageBank s.mem (stack+128) 8 0

private theorem edits (m : Memory) (x : Interval) : Edit m (install m (output x)) := by
  refine ⟨installed _ _,?_⟩
  intro a k v old pair scratch
  apply Borrow.preserve _ old
  intro w mem
  have loc : ((output x).map Prod.fst).all (fun u => decide
      ((pairPA.toNat ≤ (physical u).toNat ∧ (physical u).toNat+8 ≤ pairPA.toNat+16) ∨
       (scratchPA.toNat ≤ (physical u).toNat ∧ (physical u).toNat+8 ≤ scratchPA.toNat+288))) =
      true := by kernel_rfl
  have inside := of_decide_eq_true (List.all_eq_true.mp loc _ (List.mem_map_of_mem mem))
  unfold apart at *
  omega

theorem write (h : Unpadded n j p d k l s) (space : Walk.StackSpace s.mem) :
    ∃ t, Route (pad ++ writeThird) pushPC s (rv_next% pushPC [9]) t ∧
      Output n j p d k l t ∧ Edit s.mem t.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  let x := piece p d ⟨k,l⟩
  let t := pushed s x
  have slots := StackStores.ready (output x) space
  have sep : ((output x).map Prod.fst).Pairwise Borrow.disjoint := by
    change [stack+104,stack+112,stack+24,stack+120,stack+16,stack+128].Pairwise Borrow.disjoint
    decide +kernel
  have writes := StackStores.footprint s.mem (output x) pairPA 120
  have retained := h.toStable.replace t (h.stored.keep writes)
  refine ⟨t,Route.exactRun ?_,⟨⟨retained,h.outer,h.buffered.keep writes,h.rightLo,h.rightHi,
    h.index,h.start,h.stop⟩,rfl,StackStores.read slots sep 0 _ _,StackStores.read slots sep 1 _ _,
    StackStores.read slots sep 3 _ _,StackStores.read slots sep 5 _ _⟩,edits _ _,rfl⟩
  apply Instruction.link (ops := padOps ++ storeOps) (by kernel_rfl)
  unfold output at slots
  simp only [padOps,storeOps,List.cons_append,List.nil_append]
  erw [move 0 h.emptyHi,move 0 (by exact h.emptyLo),literal 0,
    Segment.save slots (by exact congrArg (·+104) h.regs.sp) (by exact h.start),
    Segment.save slots.tail (by exact congrArg (·+112) h.regs.sp) (by exact h.stop),
    Segment.save slots.tail.tail (by exact congrArg (·+24) h.regs.sp),
    Segment.save slots.tail.tail.tail (by exact congrArg (·+120) h.regs.sp),
    Segment.save slots.tail.tail.tail.tail (by exact congrArg (·+16) h.regs.sp),
    Segment.save slots.tail.tail.tail.tail.tail (by exact congrArg (·+128) h.regs.sp)]
  rfl

end M0.Runtime.FrameAllocator.Iterator
