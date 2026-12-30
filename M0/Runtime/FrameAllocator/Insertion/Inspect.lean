import M0.Runtime.FrameAllocator.Insertion.ProbeCode
import Batteries.Tactic.OpenPrivate

namespace M0.Runtime.FrameAllocator.Insertion.Inspect
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Metadata Metadata.Borrow Allocation
open PadIntegral (branch load literal core)
open private M0.Runtime.Metadata.Borrow.call from M0.Runtime.Metadata.Borrow.Proof
open Probe (Keeps Different)

set_option maxRecDepth 65536
set_option maxHeartbeats 1550000

variable {s t : State} {lo base sp p id : PAddr} {k : Nat} {b : BootConfig} {c : Code}

def called (p : PAddr) (s : State) (sp lo : PAddr) (k : Nat) : State :=
  let a := Unused.cursor lo >>> 6
  let r := ((s.regs.set 20 1).set 10 a).set 20 ((1 : PAddr) <<< 51)
  let r := (r.set 10 (a <<< 12)).set 10 ((a <<< 12) + ((1 : PAddr) <<< 51))
  let r := (r.set 11 (Buddy.buddyAddr lo k)).set 10 (dst sp)
  ⟨r.set 1 (p+150),s.mem⟩

theorem locateRun (link : Linked p c) (h : Inputs s lo base sp k) :
    Early.run (p+124) s c.locate imageBank = some (Resolve.entry,called p s sp lo k) := by
  let a := Unused.cursor lo >>> 6
  let bit := (1 : PAddr) <<< 51
  have cursor : s.regs.get 9 >>> 6 = a := by rw [h.cursor]
  have xor : ((a <<< 12) + bit) ^^^ s.regs.get 19 = Buddy.buddyAddr lo k := by
    rw [h.size]; exact Buddy.fromCursor h.aligned k
  apply Instruction.link link.locate
  unfold locateOps
  erw [literal 1,Segment.shr a (by exact cursor),Segment.shl bit,Segment.shl (a <<< 12),
    Segment.add ((a <<< 12)+bit),
    core 11 (Buddy.buddyAddr lo k) (by
      simp only [Action.compute,checkedWrite,applyWord_eq]
      erw [xor]; rfl),
    Steps.addi (dst sp) (by exact congrArg (·+16) h.ptr),
    M0.Runtime.Metadata.Borrow.call Resolve.entry link.call]
  erw [RegMap.set_set_same]
  rfl

theorem statusRun (link : Linked p c) {x : BitVec 8} (ptr : t.regs.get 2 = sp)
    (ok : PadIntegral.Read imageBank t.mem (dst sp) 1 x) :
    Early.run (p+150) t c.status imageBank = some (if x = 0 then p+156 else p+288,
      t.set 10 (x.setWidth 64)) := by
  have cond : bcond .BNE (Load.lbu.extend x) 0 = decide (x ≠ 0) := by
    exact (by decide +kernel : ∀ v : BitVec 8,
      bcond .BNE (Load.lbu.extend v) 0 = decide (v ≠ 0)) x
  apply Instruction.link link.status
  unfold statusOps
  erw [load (op := .lbu) (x := x) ok (congrArg (·+16) ptr),
    branch _ link.exit (by exact cond)]
  simp only [decide_eq_true_eq,ne_eq,ite_not]
  rfl

theorem pointerRun (link : Linked p c) (ptr : t.regs.get 2 = sp)
    (ok : Resolve.Found t.mem (dst sp) lo) :
    Early.run (p+156) t c.ptr imageBank = some (p+158,t.set 10 (Unused.cursor lo)) := by
  apply Instruction.link link.ptr
  unfold ptrOps
  erw [load (op := .ld) (x := Unused.cursor lo) ok.2
    (by erw [ptr,show dst sp = sp+16 from rfl,BitVec.add_assoc]; rfl)]
  rfl

theorem active_iff (h : Inputs s lo base sp k) :
    active b lo k = true ↔ Slot.Frame b (Buddy.buddyAddr lo k) := by
  simp only [active,Bool.and_eq_true,Bool.not_eq_true',Resolve.below,Resolve.above,
    decide_eq_false_iff_not,BitVec.not_lt,BitVec.not_le]
  exact ⟨fun r => ⟨r.1,r.2,Buddy.alignedAddr h.aligned h.small⟩,fun r => ⟨r.lower,r.upper⟩⟩

theorem run (link : Linked p c) (h : Inputs s lo base sp k)
    (pub : Track.Published (Track.region b) s.mem) (out : Resolve.Output (dst sp) s.mem) :
    ∃ t, Early.run (p+124) s (approach c b lo k) imageBank =
        some (if active b lo k then p+156 else p+288,t) ∧
      Keeps s t ∧ Writes s.mem t.mem (physical (dst sp)) 16 ∧
      (active b lo k = true → t.regs.get 8 = bucketVA base k ∧
        Slot.Frame b (Buddy.buddyAddr lo k) ∧ Resolve.Found t.mem (dst sp) (Buddy.buddyAddr lo k)) := by
  have ready : Resolve.Ready b (called p s sp lo k) (dst sp) (Buddy.buddyAddr lo k) (p+150) :=
    ⟨rfl,link.even,rfl,rfl,Buddy.alignedAddr h.aligned h.small,pub,out⟩
  obtain ⟨u,exec,step⟩ := Resolve.run ready
  have first := Early.run_chain (locateRun link h) exec
  have ptr : u.regs.get 2 = sp := (step.keeps 2 (by decide)).trans h.ptr
  have keeps (x : PAddr) : Keeps s (u.set 10 x) := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> exact step.keeps _ (by decide)
  rcases step.result with ⟨f,result⟩ | ⟨no,result⟩
  · have yes := (active_iff h).mpr f
    rw [yes]
    exact ⟨_,Early.run_chain first (statusRun link (t := u) ptr result.1),keeps 0,step.writes,
      fun _ => ⟨(step.keeps 8 (by decide)).trans h.list,f,result⟩⟩
  have off : active b lo k = false := Bool.eq_false_iff.mpr (fun hit => no ((active_iff h).mp hit))
  rw [off]
  exact ⟨_,Early.run_chain first (statusRun link (t := u) ptr result.1),keeps 1,step.writes,
    by intro hit; contradiction⟩

end M0.Runtime.FrameAllocator.Insertion.Inspect
