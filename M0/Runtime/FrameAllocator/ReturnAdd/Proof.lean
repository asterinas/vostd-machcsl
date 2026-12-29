import M0.Runtime.FrameAllocator.ReturnAdd.Spec
import M0.Runtime.Metadata.Borrow.Segment.Release
import M0.Runtime.Metadata.Callee.Restore

/-! The size store precedes the release fence. Neither saved SIE
flag was set at entry. Both conditional branches must therefore skip
the CSR writes, preserving the same translation and interrupt state. -/
namespace M0.Runtime.FrameAllocator.ReturnAdd
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open Metadata Metadata.Borrow Allocation
open PadIntegral (Read load core branch)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

private def publishOps := rv_ops% publish
private def checkOps := rv_ops% checks

def published (m : Memory) (total : PAddr) := put buddyPA 8 total m
def released (m : Memory) (total : PAddr) := put (buddyPA+8) 1 0 (published m total)

def regs (q : RegMap) (total : PAddr) := ((q.set 12 Buddy.base).set 10 total).set 11 0

variable {s : State} {r : RegMap} {total : PAddr}

theorem writes (m : Memory) (total : PAddr) : Writes m (released m total) buddyPA 9 :=
  ((Writes.store m buddyPA 8 total).widen (Nat.le_refl _) (by decide +kernel)).trans
    ((Writes.store (published m total) (buddyPA+8) 1 0).widen
      (by decide +kernel) (by decide +kernel))

private theorem lock (h : Ready r s total) (whole : Whole (buddyPA+8) 4 s.mem) :
    Has (published s.mem total) (buddyPA+8) 1 ∧
    Word (released s.mem total) (buddyPA+8) 4 0 :=
  Allocation.release (whole.put _ _ _) (other h.locked (by decide +kernel) _)

private theorem publishRun (h : Ready r s total) :
    Early.run entry s publish imageBank =
      some (releasePC,⟨regs s.regs total,published s.mem total⟩) := by
  have base : Read imageBank s.mem (Add.sp+8) 8 Buddy.base := ⟨by decide +kernel,h.owner⟩
  have value : Read imageBank s.mem (Buddy.base+0x410) 8 total := ⟨by decide +kernel,h.count⟩
  let r' := (s.regs.set 12 Buddy.base).set 10 total
  have flag : r'.get 19 &&& 1 = 0 := by
    change s.regs.get 19 &&& 1 = 0
    rw [h.zero]
    rfl
  apply Instruction.link (ops := publishOps) (by kernel_rfl)
  unfold publishOps
  erw [load (op := .ld) (x := Buddy.base) base (congrArg (·+8) h.sp),
    load (op := .ld) (x := total) value,
    core (r := r') 11 0 (by
      simp only [Action.compute,applyWord_eq]
      erw [flag]; rfl),
    Segment.store (op := .sd) (va := Buddy.base) (by decide +kernel) h.size total]
  rfl

private theorem releaseRun (h : Ready r s total) (whole : Whole (buddyPA+8) 4 s.mem) :
    Early.run releasePC ⟨regs s.regs total,published s.mem total⟩ (release ++ checks)
      imageBank = some (popPC,⟨(regs s.regs total).set 18 0,released s.mem total⟩) := by
  have status : Read imageBank (released s.mem total) (Add.sp+16) 8 0 :=
    ⟨by decide +kernel,(writes s.mem total).keep h.status (by decide +kernel)⟩
  apply Instruction.link (ops := Segment.releaseOps releasePC 12 8 ++ checkOps) (by kernel_rfl)
  apply (Segment.unlockAt (r := regs s.regs total) (va := Buddy.lock) releasePC
    (by decide +kernel) (lock h whole).1 rfl checkOps).trans
  unfold checkOps
  erw [load (op := .ld) (x := 0) status (congrArg (·+16) h.sp),
    branch (dest := testPC) true (by decide +kernel) (by rfl) (by kernel_rfl),
    branch (dest := popPC) true (by decide +kernel) (by rfl) (by kernel_rfl)]
  rfl

theorem run (h : Ready r s total) (whole : Whole (buddyPA+8) 4 s.mem) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post r s t total := by
  let q := (regs s.regs total).set 18 0
  have edit := writes s.mem total
  have saved := h.saved.keep edit
  have decoded : pop.map Site.instruction = Callee.restoreOps popPC := by kernel_rfl
  have last := Callee.restore (q := q) (ra := exitPC) decoded saved h.sp
    (by rw [h.stack]; decide +kernel) (by rw [h.ra]; decide +kernel)
  have path := run_chain (run_chain (publishRun h) (releaseRun h whole)) last
  rw [← List.append_assoc publish release checks] at path
  have pub : Word (released s.mem total) buddyPA 8 total :=
    other (same h.size total) (by decide +kernel) _
  exact ⟨_,path,Callee.restored_regs r q,h.stack,h.gp,pub,(lock h whole).2,
    edit.keep h.count (by decide +kernel),edit⟩

end M0.Runtime.FrameAllocator.ReturnAdd
