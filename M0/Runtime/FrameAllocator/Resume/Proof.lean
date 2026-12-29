import M0.Code.Advance
import M0.Runtime.FrameAllocator.Resume.Spec
import M0.Runtime.FrameAllocator.Iterator.Proof

/-! Re-enter the selector only after reloading the saved third
index, reading its second interval and checking that it is empty.
The remainder follows the same inner/outer logic as a fresh row. -/
namespace M0.Runtime.FrameAllocator.Resume
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow
open Scan (Interval)
open FrameAllocator.Iterator (Item nested successor)
open Take (stack)
open PadIntegral (load branch literal)

set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

private def resetOps := rv_ops% reset
private def endOps := rv_ops% Iterator.exhausted

def restored (r : RegMap) :=
  let a := (((r.set 16 1).set 5 (stack+48)).set 6 (stack+104)).set 7 (stack+216)
  let b := (((a.set 28 (stack+328)).set 29 8).set 30 2).set 31 (stack+64)
  (b.set 1 6).set 15 1

variable {n j : Nat} {p : Pair} {d : Interval} {x : Item} {s : State}

private theorem reload (h : Ready n j p d x s) :
    Early.run entry s reset imageBank = some (Iterator.entry,⟨restored s.regs,s.mem⟩) := by
  apply Instruction.link (ops := resetOps) (by kernel_rfl)
  unfold resetOps
  have sp := h.regs.sp
  erw [literal 1,Steps.addi (stack+48) (by exact congrArg (·+48) sp),
    Steps.addi (stack+104) (by exact congrArg (·+104) sp),
    Steps.addi (stack+216) (by exact congrArg (·+216) sp),
    Steps.addi (stack+328) (by exact congrArg (·+328) sp),
    literal 8,literal 2,Steps.addi (stack+64) (by exact congrArg (·+64) sp),literal 6,
    load (op := .ld) (x := 1) h.spilled.resume (congrArg (·+8) sp),Steps.jump Iterator.entry]
  rfl

private theorem endRun (idx : s.regs.get 15 = 2) :
    Early.run (rv_next% Iterator.entry [14]) s Iterator.exhausted imageBank =
      some (Iterator.secondPC,⟨s.regs.set 11 2,s.mem⟩) := by
  have eq : bcond .BEQ (s.regs.get 15) 2 = true := by rw [idx]; rfl
  apply Instruction.link (ops := endOps) (by kernel_rfl)
  unfold endOps
  erw [literal 2,branch (dest := Iterator.secondPC) true (by decide +kernel)
    (by exact eq) (by kernel_rfl)]
  rfl

theorem retry (h : Ready n j p d x s) :
    ∃ t, Route sites entry s Iterator.secondPC t ∧
      Iterator.Inner n j p d x.outer (some x.inner) t ∧ t.mem = s.mem ∧
      t.regs.get 3 = s.regs.get 3 := by
  let a := State.mk (restored s.regs) s.mem
  let b := State.mk (Iterator.readRegs a.regs d true) s.mem
  let c := State.mk (Iterator.extracted b.regs ⟨0,0⟩ .right) s.mem
  let t := State.mk (c.regs.set 11 2) s.mem
  have load := Iterator.pullRun (s := a) true h.regs.sp h.spilled.exclude rfl
  have read := Iterator.readLast (s := b) .right ⟨0,0⟩ rfl rfl h.spilled.nextLo h.spilled.nextHi
  have stop := endRun (s := c) rfl
  have path := Route.exactRun (run_chain (run_chain (run_chain (reload h) load) read) stop)
  obtain ⟨sp,idx,limit,lo,active,outer,hi,ptr,first,last⟩ := h.regs
  refine ⟨t,path.grow ?_,⟨⟨⟨⟨sp,limit,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,ptr⟩,
    h.spilled.lo,lo,hi,rfl,rfl,rfl,rfl⟩,outer,h.spilled.hi,first,last,active,idx⟩,rfl,rfl⟩
  intro y hy
  simp only [sites,added,Iterator.sites,Iterator.added,Iterator.third,List.mem_append] at hy ⊢
  grind only

theorem run (h : Ready n j p d x s) :
    ∃ t, Route sites entry s (Iterator.dest (successor p d x)) t ∧
      Iterator.Post n j p d (successor p d x) s t := by
  obtain ⟨v,path,inner,mem,gp⟩ := retry h
  have space : Walk.StackSpace v.mem := by rw [mem]; exact h.space
  obtain ⟨t,route,post⟩ := Iterator.afterInner inner space
    (fun _ pos available => Iterator.walk pos available)
  exact ⟨t,path.thenRun (route.right added),post.prepend (Iterator.noChange mem) gp⟩

end M0.Runtime.FrameAllocator.Resume
