import M0.Code.Advance
import M0.Runtime.FrameAllocator.Iterator.Stable
import M0.Runtime.Metadata.Steps

/-! Reload the two remaining exclusions. The two outer switch flags
are clear on the first pass and set when add_memory returns. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow
open Scan (Interval)
open Take (stack)
open PadIntegral (move branch load core)

set_option maxRecDepth 65536
set_option maxHeartbeats 1250000

private def fetchOps := rv_ops% fetch
private def pickOps := rv_ops% pick
private def jumpOps := rv_ops% jumpSkip
private def skipOps := rv_ops% skipHigh

def bit (mode : Bool) : PAddr := if mode then 1 else 0

def readRegs (r : RegMap) (d : Interval) (mode : Bool) :=
  ((((r.set 10 d.lo).set 12 d.hi).set 13 0).set 14 0).set 11 (bit mode)

variable {n j : Nat} {s : State} {p : Pair} {d : Interval}

theorem pullRun (mode : Bool) (sp : s.regs.get 2 = stack) (h : Exclusions s.mem d)
    (flag : s.regs.get 16 = bit mode) :
    Early.run entry s fetch imageBank =
      some (if mode then retryPC else bypassPC,⟨readRegs s.regs d mode,s.mem⟩) := by
  have cmp : bcond .BEQ (bit mode) 0 = !mode := by cases mode <;> rfl
  let r := (((s.regs.set 10 d.lo).set 12 d.hi).set 13 0).set 14 0
  have masked : r.get 16 &&& 1 = bit mode := by
    change s.regs.get 16 &&& 1 = _
    rw [flag]; cases mode <;> rfl
  apply Instruction.link (ops := fetchOps) (by kernel_rfl)
  unfold fetchOps
  erw [load (op := .ld) (x := d.lo) h.lower (congrArg (·+48) sp),
    load (op := .ld) (x := d.hi) h.upper (congrArg (·+56) sp),
    load (op := .ld) (x := 0) h.empty.lo (congrArg (·+64) sp),
    load (op := .ld) (x := 0) h.empty.hi (congrArg (·+72) sp),
    core (r := r) 11 (bit mode) (by
      simp only [Action.compute,applyWord_eq]
      erw [masked]; rfl),
    branch (dest := bypassPC) _ (by decide +kernel) (by exact cmp) (by kernel_rfl)]
  cases mode <;> rfl

theorem pickRun (mode : Bool) (flag : s.regs.get 22 = bit mode) :
    Early.run secondPC s pick imageBank =
      some (if mode then (rv_next% secondPC [2]) else skipPC,⟨s.regs.set 15 (bit mode),s.mem⟩) := by
  have cmp : bcond .BEQ (bit mode) 0 = !mode := by cases mode <;> rfl
  have masked : s.regs.get 22 &&& 1 = bit mode := by rw [flag]; cases mode <;> rfl
  apply Instruction.link (ops := pickOps) (by kernel_rfl)
  unfold pickOps
  erw [core 15 (bit mode) (by
      simp only [Action.compute,applyWord_eq]
      erw [masked]; rfl),
    branch (dest := skipPC) _ (by decide +kernel) (by exact cmp) (by kernel_rfl)]
  cases mode <;> rfl

theorem enter (h : Ready n j p d s) :
    ∃ t, Route initial entry s firstPC t ∧ First n j p d none t ∧
      t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  let r := readRegs s.regs d false
  let u := r.set 11 (r.get 15)
  let v := u.set 15 0
  let t := State.mk (v.set 15 (v.get 8)) s.mem
  have init := pullRun false h.pos.regs.sp h.exclude h.pos.initial
  have second : Early.run bypassPC ⟨r,s.mem⟩ jumpSkip imageBank =
      some (secondPC,⟨u,s.mem⟩) := by
    apply Instruction.link (ops := jumpOps) (by kernel_rfl)
    unfold jumpOps
    erw [move (r.get 15),Steps.jump secondPC]
    rfl
  have pick := pickRun (s := ⟨u,s.mem⟩) false h.pos.first
  have first : Early.run skipPC ⟨v,s.mem⟩ skipHigh imageBank = some (firstPC,t) := by
    apply Instruction.link (ops := skipOps) (by kernel_rfl)
    unfold skipOps
    erw [move (v.get 8)]
    rfl
  obtain ⟨⟨sp,limit,high,third,second',first',usable,two,tail,level⟩,ptr⟩ := h.pos.regs
  exact ⟨t,Route.exactRun (run_chain (run_chain (run_chain init second) pick) first),
    ⟨⟨⟨⟨sp,limit,high,third,second',first',usable,two,tail,level⟩,ptr⟩,h.pos.stored,
      h.pos.rightLo,h.pos.rightHi,rfl,rfl,rfl,rfl⟩,h.pos.index⟩,rfl,rfl⟩

end M0.Runtime.FrameAllocator.Iterator
