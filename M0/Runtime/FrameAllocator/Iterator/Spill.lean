import M0.Runtime.FrameAllocator.Iterator.Clamp
import M0.Runtime.Metadata.StackStores

/-! Installing the high split preserves the low split. The outer
cursor advances to s3 and the inner cursor starts at zero. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow
open Scan (Side Interval)
open Take (stack)
open PadIntegral (literal move)

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

private def ops := rv_ops% spill

def pairs (q : Pair) : Stores :=
  [(stack+216,q.left.lo),(stack+224,q.left.hi),(stack+232,q.right.lo),(stack+240,q.right.hi)]

def initialized (r : RegMap) (k : Side) :=
  ((((r.set 21 0).set 8 0).set 20 1).set 23 k.index).set 22 1

variable {n j : Nat} {s : State} {p : Pair} {d : Interval} {k : Side}

private theorem table {m : Memory} {q : Pair} (h : CanStore m (pairs q)) :
    Buffered (install m (pairs q)) (stack+216) q := by
  have sep : ((pairs q).map Prod.fst).Pairwise Borrow.disjoint := by
    change [stack+216,stack+224,stack+232,stack+240].Pairwise Borrow.disjoint
    decide +kernel
  exact ⟨StackStores.read h sep 0 _ _,StackStores.read h sep 1 _ _,
    StackStores.read h sep 2 _ _,StackStores.read h sep 3 _ _⟩

private theorem spillRun (h : ToSpill n j p d k s) (space : Walk.StackSpace s.mem) :
    ∃ t, Early.run spillPC s spill imageBank = some (secondPC,t) ∧
      Inner n j p d k none t ∧ Scratch s.mem t.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  let q := nested p d k
  let m := install s.mem (pairs q)
  let t := State.mk (initialized s.regs k) m
  have slots := StackStores.ready (pairs q) space
  have write := StackStores.footprint s.mem (pairs q) (physical (stack+216)) 32
  have stored := h.stored.keep write
  have edit : Scratch s.mem m := write.widen (by decide +kernel) (by decide +kernel)
  refine ⟨t,?_,⟨h.toStable.replace t stored,rfl,table slots,h.rightLo,h.rightHi,rfl,rfl⟩,
    edit,rfl⟩
  apply Instruction.link (ops := ops) (by kernel_rfl)
  unfold ops
  unfold pairs at slots
  erw [literal 0,literal 0,
    Segment.save slots (by exact congrArg (·+216) h.regs.sp) (by exact h.leftLo),
    Segment.save slots.tail (by exact congrArg (·+224) h.regs.sp) (by exact h.leftHi),
    Segment.save slots.tail.tail (by exact congrArg (·+232) h.regs.sp) (by exact h.rightLo),
    Segment.save slots.tail.tail.tail (by exact congrArg (·+240) h.regs.sp) (by exact h.rightHi),
    literal 1,move k.index (by exact h.index),literal 1]
  rfl

theorem highRun (h : Chosen n j p d k s) (space : Walk.StackSpace s.mem) :
    ∃ t, Route high cutPC s secondPC t ∧ Inner n j p d k none t ∧
      Scratch s.mem t.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  obtain ⟨u,first,bound,mem,gp⟩ := bounds h
  obtain ⟨v,adjust,ready,same,reg⟩ := clampRun bound
  have available : Walk.StackSpace v.mem := by rw [same,mem]; exact space
  obtain ⟨t,store,done,write,keep⟩ := spillRun ready available
  rw [same,mem] at write
  exact ⟨t,(first.append adjust).append (Route.exactRun store),done,write,keep.trans (reg.trans gp)⟩

end M0.Runtime.FrameAllocator.Iterator
