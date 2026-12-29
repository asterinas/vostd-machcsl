import M0.Code.Advance
import M0.Runtime.FrameAllocator.Iterator.High

/-! The high cut reuses the low cut's arithmetic mask. Both
comparison blocks jump to the same four-word buffer fill. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow
open Scan (Interval Side)
open PadIntegral (move branch)

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

private def jumpOps := rv_ops% activeTrim
private def trimOps := rv_ops% trim

def checkHigh (used : Bool) := if used then active else inactive
def delta (used : Bool) : BitVec 13 := if used then 0x1f7e else 0x1f64

private theorem decoded (used : Bool) :
    (checkHigh used).map Site.instruction = maskOps (highPC used) 15 10 12 ++
      [⟨highPC used+8,highPC used+12,.core (.simple (.branch .BLTU 17 15 (delta used)))⟩] :=
  by cases used <;> kernel_rfl

structure ToSpill (n j : Nat) (p : Pair) (d : Interval) (k : Side) (s : State) : Prop
    extends Stable n j p d s where
  index : s.regs.get 19 = k.index
  leftLo : s.regs.get 16 = (nested p d k).left.lo
  leftHi : s.regs.get 17 = (nested p d k).left.hi
  rightLo : s.regs.get 26 = (nested p d k).right.lo
  rightHi : s.regs.get 27 = (nested p d k).right.hi

variable {n j : Nat} {s : State} {p : Pair} {d : Interval} {k : Side}

private theorem testRun (h : Bounds n j p d k s) (used : Bool) :
    Route (active ++ inactive) (highPC used) s
      (if (p.get k).hi.ult (boundary d) then spillPC else highPC used+12)
      ⟨s.regs.set 15 (boundary d),s.mem⟩ := by
  have cmp : bcond .BLTU (s.regs.get 17) (boundary d) =
      (p.get k).hi.ult (boundary d) := by rw [h.stop]; rfl
  have offset : highPC used+8 + (delta used).signExtend 64 = spillPC := by
    cases used <;> kernel_rfl
  refine ⟨checkHigh used,?_,Instruction.link (decoded used) ?_⟩
  · unfold checkHigh
    split
    · exact fun _ hit => List.mem_append_left _ hit
    exact fun _ hit => List.mem_append_right _ hit
  erw [FrameAllocator.mask (highPC used) 15 10 12 d h.base h.tail,
    branch (dest := spillPC) _ (by decide +kernel) (by exact cmp) (by exact offset)]
  rfl

private theorem trimRun (used : Bool) (t : State) :
    Route (activeTrim ++ trim) (highPC used+12) t spillPC
      ⟨t.regs.set 17 (t.regs.get 15),t.mem⟩ := by
  have tail : Early.run (rv_next% cutPC [18]) t trim imageBank =
      some (spillPC,⟨t.regs.set 17 (t.regs.get 15),t.mem⟩) := by
    apply Instruction.link (ops := trimOps) (by kernel_rfl)
    unfold trimOps
    erw [move (t.regs.get 15),Steps.jump spillPC]
    rfl
  cases used
  · exact Route.right activeTrim (Route.exactRun tail)
  apply Route.exactRun
  apply run_chain _ tail
  apply Instruction.link (ops := jumpOps) (by kernel_rfl)
  unfold jumpOps
  erw [Steps.jump (rv_next% cutPC [18])]
  rfl

theorem clampRun (h : Bounds n j p d k s) :
    ∃ t, Route clamp (highPC d.nonempty) s spillPC t ∧ ToSpill n j p d k t ∧
      t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  have head := testRun h d.nonempty
  let u := State.mk (s.regs.set 15 (boundary d)) s.mem
  unfold clamp
  rw [List.append_assoc (active ++ inactive)]
  cases eq : (p.get k).hi.ult (boundary d)
  · rw [eq] at head
    let t := State.mk (u.regs.set 17 (boundary d)) s.mem
    refine ⟨t,head.append (trimRun d.nonempty u),⟨h.toStable.replace t h.stored,h.index,
      ?_,?_,h.loBound,h.hiBound⟩,rfl,rfl⟩
    · rw [nested,leftLo]; exact h.start
    rw [nested,leftHi,eq]; rfl
  rw [eq] at head
  refine ⟨u,head.left _,⟨h.toStable.replace u h.stored,h.index,?_,?_,h.loBound,h.hiBound⟩,rfl,rfl⟩
  · rw [nested,leftLo]; exact h.start
  rw [nested,leftHi,eq]; exact h.stop

end M0.Runtime.FrameAllocator.Iterator
