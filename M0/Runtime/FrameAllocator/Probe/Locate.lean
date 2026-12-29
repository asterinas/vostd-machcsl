import M0.Runtime.FrameAllocator.Probe.Rank
import M0.Runtime.FrameAllocator.Insert.Proof
import M0.Runtime.FrameAllocator.Resolve.Link
import Batteries.Tactic.OpenPrivate

/-! Recover the physical address from the descriptor pointer, flip
the chunk-size bit and invoke the same checked lookup used on entry. -/
namespace M0.Runtime.FrameAllocator.Probe
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow Allocation
open PadIntegral (branch load literal core)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof

set_option maxRecDepth 65536
set_option maxHeartbeats 1400000

variable {s t u : State} {lo id : PAddr} {k : Nat} {b : BootConfig}

private def locateOps := rv_ops% locate
private def statusOps := rv_ops% status
private def ptrOps := rv_ops% ptr

def called (t : State) (lo : PAddr) (k : Nat) : State :=
  let a := Unused.cursor lo >>> 6
  let r := ((t.regs.set 20 1).set 10 a).set 20 ((1 : PAddr) <<< 51)
  let r := (r.set 10 (a <<< 12)).set 10 ((a <<< 12) + ((1 : PAddr) <<< 51))
  let r := (r.set 11 (Buddy.buddyAddr lo k)).set 10 Insert.dst
  ⟨r.set 1 resumePC,t.mem⟩

theorem locateRun (h : Inputs s lo k) (sel : Selected s t k) :
    Early.run locatePC t locate imageBank = some (Resolve.entry,called t lo k) := by
  let a := Unused.cursor lo >>> 6
  let bit := (1 : PAddr) <<< 51
  have cursor : t.regs.get 9 >>> 6 = a := by
    rw [sel.keeps 9 (by decide),h.cursor]
  have xor : ((a <<< 12) + bit) ^^^ t.regs.get 19 = Buddy.buddyAddr lo k := by
    rw [sel.keeps 19 (by decide),h.size]
    exact Buddy.fromCursor h.aligned k
  have ptr : t.regs.get 2 + 16 = Insert.dst := by
    rw [sel.keeps 2 (by decide),h.sp]; rfl
  apply Instruction.link (ops := locateOps) (by kernel_rfl)
  unfold locateOps
  erw [literal 1,Segment.shr a (by exact cursor),Segment.shl bit,Segment.shl (a <<< 12),
    Segment.add ((a <<< 12)+bit),
    core 11 (Buddy.buddyAddr lo k) (by
      simp only [Action.compute,checkedWrite,applyWord_eq]
      erw [xor]; rfl),
    Steps.addi Insert.dst (by exact ptr),M0.Runtime.Metadata.Borrow.call Resolve.entry]
  erw [RegMap.set_set_same]
  rfl

theorem callReady (h : Search b s lo k id) (sel : Selected s t k) :
    Resolve.Ready b (called t lo k) Insert.dst (Buddy.buddyAddr lo k) resumePC := by
  refine ⟨rfl,by decide +kernel,rfl,rfl,Buddy.alignedAddr h.aligned h.small,?_,
    Insert.output (s := called t lo k) ?_⟩
  · change Track.Published _ t.mem
    rw [sel.mem]; exact h.pub
  change Walk.StackSpace t.mem
  rw [sel.mem]; exact h.space

theorem statusRun {x : BitVec 8} (sp : u.regs.get 2 = Insert.sp)
    (ok : PadIntegral.Read imageBank u.mem Insert.dst 1 x) :
    Early.run resumePC u status imageBank = some (if x = 0 then ptrPC else exitPC,
      u.set 10 (x.setWidth 64)) := by
  have cond : bcond .BNE (Load.lbu.extend x) 0 = decide (x ≠ 0) := by
    exact (by decide +kernel : ∀ v : BitVec 8,
      bcond .BNE (Load.lbu.extend v) 0 = decide (v ≠ 0)) x
  apply Instruction.link (ops := statusOps) (by kernel_rfl)
  unfold statusOps
  erw [load (op := .lbu) (x := x) ok (congrArg (·+16) sp),
    branch (dest := exitPC) (decide (x ≠ 0)) (by decide +kernel)
      (by exact cond) (by kernel_rfl)]
  simp only [decide_eq_true_eq,ne_eq,ite_not]
  rfl

theorem pointerRun {a : PAddr} (sp : u.regs.get 2 = Insert.sp)
    (ok : Resolve.Found u.mem Insert.dst a) :
    Early.run ptrPC u ptr imageBank = some (readPC,u.set 10 (Unused.cursor a)) := by
  apply Instruction.link (ops := ptrOps) (by kernel_rfl)
  unfold ptrOps
  erw [load (op := .ld) (x := Unused.cursor a) ok.2 (congrArg (·+24) sp)]
  rfl

structure Seen (s u : State) (k : Nat) : Prop where
  keeps : Keeps s u
  list : u.regs.get 8 = Buddy.buddyVA k
  writes : Writes s.mem u.mem (physical Insert.dst) 16

theorem seen (sel : Selected s t k) (step : Resolve.Post b (called t lo k) u Insert.dst
    (Buddy.buddyAddr lo k)) (x : PAddr) : Seen s (u.set 10 x) k := by
  refine ⟨?_,(step.keeps _ (by decide)).trans sel.list,?_⟩
  · intro i hi
    have before := sel.keeps i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact (step.keeps _ (by decide)).trans before
  rw [← sel.mem]; exact step.writes

end M0.Runtime.FrameAllocator.Probe
