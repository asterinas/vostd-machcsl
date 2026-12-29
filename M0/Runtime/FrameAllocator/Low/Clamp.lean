import M0.Code.Advance
import M0.Runtime.FrameAllocator.Low.Read
import M0.Runtime.FrameAllocator.Boundary

/-! The duplicated clamp sequence chooses the smaller of the
region end and the low pool base. The empty-pool path first
moves the empty interval into the second result slot. -/
namespace M0.Runtime.FrameAllocator.Low
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow M0.Regions.Normalize
open Scan (Interval)
open PadIntegral (branch move)
open Mark.Select (stop)

set_option maxHeartbeats 1450000
set_option maxRecDepth 65536

private def emptyOps := rv_ops% empty
private def trimOps := rv_ops% trim
private def keepOps := rv_ops% keep

structure Candidate (n j : Nat) (x d : Interval) (t : State) : Prop where
  regs : AtRow t.regs n j
  start : t.regs.get 10 = x.lo
  stop : t.regs.get 12 = x.hi
  base : t.regs.get 14 = d.lo
  tail : t.regs.get 13 = d.hi
  rightLo : t.regs.get 18 = (cut x d).right.lo
  rightHi : t.regs.get 24 = (cut x d).right.hi

structure Split (n j : Nat) (p : Pair) (s : State) : Prop where
  regs : AtRow s.regs n j
  start : s.regs.get 10 = p.left.lo
  stop : s.regs.get 12 = p.left.hi
  rightLo : s.regs.get 18 = p.right.lo
  rightHi : s.regs.get 24 = p.right.hi

variable {s : State} {n j : Nat} {x : Region} {d y : Interval}

theorem prepare (h : Ready n j x d s) :
    ∃ t, Route (gather ++ empty) entry s (maskPC d.nonempty) t ∧
      Candidate n j (source x) d t ∧ t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  have head := loadedRun h
  obtain ⟨⟨sp,limit,high,third,second,first,usable,two,tail,level⟩,ptr⟩ := h.regs
  cases eq : d.nonempty
  · rw [rightPC,eq] at head
    let u := loaded s x d
    let t : State := ⟨(u.regs.set 24 d.hi).set 18 d.lo,u.mem⟩
    have run : Early.run emptyPC u empty imageBank = some (maskPC false,t) := by
      apply Instruction.link (ops := emptyOps) (by kernel_rfl)
      unfold emptyOps
      erw [move d.hi,move d.lo]
      rfl
    refine ⟨t,head.append (Route.exactRun run),⟨⟨⟨sp,limit,high,third,second,first,usable,two,
      tail,level⟩,ptr⟩,rfl,rfl,rfl,rfl,?_,?_⟩,rfl,rfl⟩
    all_goals rw [rightPiece,eq]; rfl
  rw [rightPC,eq] at head
  refine ⟨_,head.left empty,⟨⟨⟨sp,limit,high,third,second,first,usable,two,tail,level⟩,ptr⟩,
    rfl,rfl,rfl,rfl,?_,?_⟩,rfl,rfl⟩
  all_goals rw [rightPiece,eq]; rfl

def masked (s : State) (d : Interval) : State := ⟨s.regs.set 13 (boundary d),s.mem⟩

def branchPC (used small : Bool) :=
  if small then (if used then savePC else (rv_next% emptyPC [6])) else trimPC

private theorem compare (h : Candidate n j y d s) :
    Route test (maskPC d.nonempty) s (branchPC d.nonempty (y.hi.ult (boundary d))) (masked s d) := by
  cases d.nonempty
  · have cond : bcond .BGEU ((s.regs.set 13 (boundary d)).get 12)
        ((s.regs.set 13 (boundary d)).get 13) = !(y.hi.ult (boundary d)) := by
      change bcond .BGEU (s.regs.get 12) (boundary d) = _
      rw [h.stop]
      rfl
    apply Route.right active
    apply Route.exactRun
    apply Instruction.link (ops := maskOps (maskPC false) 13 14 13 ++
      [⟨(maskPC false)+8,(maskPC false)+12,.core (.simple (.branch .BGEU 12 13 0x1de0))⟩]) (by kernel_rfl)
    erw [FrameAllocator.mask (maskPC false) 13 14 13 d h.base h.tail,
      branch (dest := trimPC) _ (by decide +kernel) cond (by kernel_rfl)]
    cases y.hi.ult (boundary d) <;> rfl

  have cond : bcond .BLTU ((s.regs.set 13 (boundary d)).get 12)
      ((s.regs.set 13 (boundary d)).get 13) = y.hi.ult (boundary d) := by
    change bcond .BLTU (s.regs.get 12) (boundary d) = _
    rw [h.stop]
    rfl
  apply Route.left _ inactive
  apply Route.exactRun
  apply Instruction.link (ops := maskOps (maskPC true) 13 14 13 ++
    [⟨(maskPC true)+8,(maskPC true)+12,.core (.simple (.branch .BLTU 12 13 6))⟩]) (by kernel_rfl)
  erw [FrameAllocator.mask (maskPC true) 13 14 13 d h.base h.tail,
    branch (dest := savePC) _ (by decide +kernel) cond (by kernel_rfl)]
  rfl

theorem bound (h : Candidate n j y d s) :
    ∃ t, Route (test ++ adjust) (maskPC d.nonempty) s savePC t ∧
      Split n j (cut y d) t ∧ t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  obtain ⟨⟨sp,limit,high,third,second,first,usable,two,tail,level⟩,ptr⟩ := h.regs
  have head := compare h
  cases eq : y.hi.ult (boundary d)
  · rw [eq] at head
    let u := masked s d
    let t : State := ⟨u.regs.set 12 (boundary d),u.mem⟩
    have run : Early.run trimPC u trim imageBank = some (savePC,t) := by
      apply Instruction.link (ops := trimOps) (by kernel_rfl)
      unfold trimOps
      erw [move (boundary d)]
      rfl
    refine ⟨t,head.append ((Route.exactRun run).left keep),⟨⟨⟨sp,limit,high,third,second,first,
      usable,two,tail,level⟩,ptr⟩,?_,?_,h.rightLo,h.rightHi⟩,rfl,rfl⟩
    · rw [leftLo]; exact h.start
    rw [leftHi,eq]; rfl
  rw [eq] at head
  have run : Route adjust (branchPC d.nonempty true) (masked s d) savePC (masked s d) := by
    cases d.nonempty
    · apply Route.right trim
      apply Route.exactRun
      apply Instruction.link (ops := keepOps) (by kernel_rfl)
      unfold keepOps
      erw [Steps.jump savePC]
      rfl
    exact ⟨[],List.nil_subset _,rfl⟩
  refine ⟨_,head.append run,⟨⟨⟨sp,limit,high,third,second,first,usable,two,tail,level⟩,ptr⟩,
    ?_,?_,h.rightLo,h.rightHi⟩,rfl,rfl⟩
  · rw [leftLo]; exact h.start
  rw [leftHi,eq]; exact h.stop

end M0.Runtime.FrameAllocator.Low
