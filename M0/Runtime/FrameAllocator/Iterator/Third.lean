import M0.Code.Advance
import M0.Runtime.FrameAllocator.Iterator.Pad

/-! Issue a nonempty interval to the allocator. The same buffer load
also checks the empty second piece when the caller resumes. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation
open Metadata Metadata.Borrow
open Scan (Interval Side)
open Take (stack)
open PadIntegral (move branch load literal core Read)

set_option maxRecDepth 65536
set_option maxHeartbeats 1550000

private def stageOps := rv_ops% stage
private def peekOps := rv_ops% peek
private def readOps := rv_ops% readThird

def staged (r : RegMap) (l : Side) :=
  (((r.set 22 1).set 8 l.index).set 16 1).set 11 1

def extracted (r : RegMap) (x : Interval) (side : Side) :=
  let a := ((r.set 11 2).set 11 (position (prev side) <<< 4)).set 16 (addr (stack+104) side)
  ((a.set 11 x.lo).set 16 x.hi).set 15 side.index

variable {n j : Nat} {s : State} {p : Pair} {d : Interval} {i : Option Side} {k l : Side}

private theorem stageRun (h : Output n j p d k l s) :
    Early.run (rv_next% pushPC [9]) s stage imageBank = some (retryPC,⟨staged s.regs l,s.mem⟩) := by
  apply Instruction.link (ops := stageOps) (by kernel_rfl)
  unfold stageOps
  erw [literal 1,move l.index (by exact h.index),literal 1,core 11 1,
    branch (dest := bypassPC) false (by decide +kernel) (by rfl) (by kernel_rfl),
    Steps.jump retryPC]
  rfl

theorem readLast (side : Side) (x : Interval) (base : s.regs.get 6 = stack+104)
    (idx : s.regs.get 15 = position (prev side))
    (first : Read imageBank s.mem (addr (stack+104) side) 8 x.lo)
    (last : Read imageBank s.mem (addr (stack+104) side+8) 8 x.hi) :
    Early.run retryPC s (peek ++ readThird) imageBank =
      some (if x.nonempty then exitPC else (rv_next% entry [14]),⟨extracted s.regs x side,s.mem⟩) := by
  have neq : bcond .BEQ (s.regs.get 15) 2 = false := by rw [idx]; cases side <;> rfl
  have place : s.regs.get 6 + (position (prev side) <<< 4) = addr (stack+104) side := by
    rw [base]; rfl
  have step : s.regs.get 15 + 1 = side.index := by rw [idx,bump]
  have cmp : bcond .BLTU x.lo x.hi = x.nonempty := rfl
  apply Instruction.link (ops := peekOps ++ readOps) (by kernel_rfl)
  simp only [peekOps,readOps,List.cons_append,List.nil_append]
  erw [literal 2,branch (dest := secondPC) false (by decide +kernel)
      (by exact neq) (by kernel_rfl),
    Segment.shl (position (prev side) <<< 4) (by
      change s.regs.get 15 <<< (4 : Nat) = _
      rw [idx]),
    Segment.add (addr (stack+104) side) (by exact place),Segment.deref first,
    load (op := .ld) (x := x.hi) last,Steps.addi side.index (by exact step),
    branch (dest := exitPC) _ (by decide +kernel) (by exact cmp) (by kernel_rfl)]
  rfl

private theorem issue (h : Output n j p d k l s) (ok : (piece p d ⟨k,l⟩).nonempty = true) :
    ∃ t, Route (stage ++ (peek ++ readThird)) (rv_next% pushPC [9]) s exitPC t ∧
      Arguments n j p d ⟨k,l⟩ t ∧ t.mem = s.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  let x := piece p d ⟨k,l⟩
  let u := State.mk (staged s.regs l) s.mem
  let t := State.mk (extracted u.regs x .left) s.mem
  have last := readLast (s := u) .left x h.regs.third h.fresh h.first h.last
  rw [ite_eq_left ok] at last
  exact ⟨t,Route.exactRun (run_chain (stageRun h) last),
    ⟨⟨h.toStable.replace t h.stored,h.outer,h.buffered,h.rightLo,h.rightHi,rfl,rfl⟩,
      ok,rfl,rfl,rfl,h.nextLo,h.nextHi⟩,rfl,rfl⟩

theorem thirdRun (h : Selected n j p d k l i s) (space : Walk.StackSpace s.mem)
    (ok : (piece p d ⟨k,l⟩).nonempty = true) :
    ∃ t, Route third (chosenPC i l) s exitPC t ∧ Arguments n j p d ⟨k,l⟩ t ∧
      Edit s.mem t.mem ∧ t.regs.get 3 = s.regs.get 3 := by
  obtain ⟨u,head,pre,mem,gp⟩ := unpack h
  have available : Walk.StackSpace u.mem := by rw [mem]; exact space
  obtain ⟨v,push,buffer,edit,reg⟩ := write pre available
  obtain ⟨t,submit,args,mem',gp'⟩ := issue buffer ok
  rw [mem,← mem'] at edit
  unfold third
  simp only [List.append_assoc]
  have route := (head.append push).append submit
  simp only [List.append_assoc] at route
  exact ⟨t,route,args,edit,gp'.trans (reg.trans gp)⟩

end M0.Runtime.FrameAllocator.Iterator
