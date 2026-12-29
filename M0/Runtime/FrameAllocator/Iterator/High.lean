import M0.Code.Advance
import M0.Runtime.FrameAllocator.Iterator.Stable
import M0.Runtime.FrameAllocator.Boundary

/-! The second cut uses the high-memory cursor. It leaves the
candidate in a6 and a7 until the final clamp of its upper bound. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow
open Scan (Interval Side)
open PadIntegral (move branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

private def headOps := rv_ops% highHead
private def beforeOps := rv_ops% highBefore
private def afterOps := rv_ops% highAfter
private def emptyOps := rv_ops% highEmpty

def highPC (used : Bool) := if used then (rv_next% cutPC [4]) else (rv_next% cutPC [14])
def afterRead (d : Interval) := if d.nonempty then highPC true else (rv_next% cutPC [12])

def uncapped (r : RegMap) (x d : Interval) :=
  (r.set 26 (if d.hi.ult x.lo then x.lo else d.hi)).set 27 x.hi

structure Bounds (n j : Nat) (p : Pair) (d : Interval) (k : Side) (s : State) : Prop
    extends Chosen n j p d k s where
  loBound : s.regs.get 26 = (nested p d k).right.lo
  hiBound : s.regs.get 27 = (nested p d k).right.hi

variable {n j : Nat} {s : State} {p : Pair} {d : Interval} {k : Side}

private theorem upperRun (h : Chosen n j p d k s) :
    Route (highHead ++ highBefore ++ highAfter) cutPC s (afterRead d)
      ⟨uncapped s.regs (p.get k) d,s.mem⟩ := by
  have cond : bcond .BGEU (s.regs.get 12) (s.regs.get 16) = !(d.hi.ult (p.get k).lo) := by
    rw [h.tail,h.start]; rfl
  let u := State.mk (s.regs.set 26 (p.get k).lo) s.mem
  have head : Early.run cutPC s highHead imageBank =
      some (if d.hi.ult (p.get k).lo then (rv_next% cutPC [2]) else (rv_next% cutPC [9]),u) := by
    apply Instruction.link (ops := headOps) (by kernel_rfl)
    unfold headOps
    erw [move (p.get k).lo h.start,branch (dest := (rv_next% cutPC [9])) _ (by decide +kernel)
      (by exact cond) (by kernel_rfl)]
    cases d.hi.ult (p.get k).lo <;> rfl
  cases eq : d.hi.ult (p.get k).lo
  · rw [eq] at head
    have cmp : bcond .BLTU (s.regs.get 10) (s.regs.get 12) = d.nonempty := by
      rw [h.base,h.tail]; rfl
    apply Route.append ((Route.exactRun head).left highBefore)
    apply Route.exactRun
    apply Instruction.link (ops := afterOps) (by kernel_rfl)
    unfold afterOps
    erw [move d.hi (by exact h.tail),move (p.get k).hi (by exact h.stop),
      branch (dest := highPC true) _ (by decide +kernel) (by exact cmp) (by kernel_rfl)]
    unfold uncapped
    erw [RegMap.set_set_same]
    rw [eq]; rfl
  rw [eq] at head
  have cmp : bcond .BGEU (s.regs.get 10) (s.regs.get 12) = !d.nonempty := by
    rw [h.base,h.tail]; rfl
  apply Route.left _ highAfter
  apply Route.append (Route.exactRun head)
  apply Route.exactRun
  apply Instruction.link (ops := beforeOps) (by kernel_rfl)
  unfold beforeOps
  erw [move (p.get k).hi (by exact h.stop),
    branch (dest := (rv_next% cutPC [12])) _ (by decide +kernel) (by exact cmp) (by kernel_rfl)]
  unfold uncapped afterRead
  rw [eq]
  cases d.nonempty <;> rfl

theorem bounds (h : Chosen n j p d k s) :
    ∃ t, Route compareHigh cutPC s (highPC d.nonempty) t ∧ Bounds n j p d k t ∧
      t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  have head := upperRun h
  let u := State.mk (uncapped s.regs (p.get k) d) s.mem
  cases eq : d.nonempty
  · rw [afterRead,eq] at head
    let t := State.mk ((u.regs.set 27 d.hi).set 26 d.lo) s.mem
    have empty : Early.run (rv_next% cutPC [12]) u highEmpty imageBank = some (highPC false,t) := by
      apply Instruction.link (ops := emptyOps) (by kernel_rfl)
      unfold emptyOps
      erw [move d.hi (by exact h.tail),move d.lo (by exact h.base)]
      rfl
    refine ⟨t,head.append (Route.exactRun empty),⟨⟨h.toStable.replace t h.stored,h.index,
      h.start,h.stop⟩,?_,?_⟩,rfl,rfl⟩
    all_goals rw [nested,rightPiece,eq]; rfl
  rw [afterRead,eq] at head
  refine ⟨u,head.left highEmpty,⟨⟨h.toStable.replace u h.stored,h.index,h.start,h.stop⟩,
    ?_,?_⟩,rfl,rfl⟩
  all_goals rw [nested,rightPiece,eq]; rfl

end M0.Runtime.FrameAllocator.Iterator
