import M0.Runtime.Kspace.Table.DirectMap.Resume.Spec
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic
import M0.Runtime.Metadata.Steps

/-! The inactive payload is read before it is overwritten. The zero
tag rules out the old-guard destructor. Keep the level and the guard
as separate writes, so the start VA and the enclosing frame survive. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Resume
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open PadIntegral (Read)
set_option maxRecDepth 65536
set_option maxHeartbeats 2300000
open M0.Bare
open PadIntegral (branch)
open Pool.Transfer.Caller (andi)
variable {s t : State} {base child request : PAddr} {step : Step}

def marked (s : State) (base : PAddr) (step : Step) : State :=
  let q := ((s.regs.set 10 1).set 10 (Load.lbu.extend step.byte)).set 12 step.next
  ⟨(q.set 10 step.next).set 10 (step.next - 1),
    put (physical (base + 104)) 1 (step.next.truncate 8) s.mem⟩

def inserted (s : State) (base child : PAddr) (step : Step) (old : PAddr) : State :=
  let t := marked s base step
  let slot := base + step.offset
  let q := (t.regs.set 10 step.offset).set 12 slot
  ⟨(q.set 13 0).set 10 old,put (physical (slot + 8)) 8 child
    (put (physical slot) 8 1 t.mem)⟩

def result (s : State) (base child : PAddr) (step : Step) (old : PAddr) :=
  ((inserted s base child step old).set 11 step.next).set 10 step.next

theorem lowerRun (h : Ready s base child request step) :
    Early.run entry s lower imageBank = some (slotPC,marked s base step) := by
  have ok : s.regs.get 10 &&& 1 = 1 := by rw [h.ok]; rfl
  have dec : Load.lbu.extend step.byte + (-1) = step.next := by cases step <;> rfl
  have mask : step.next &&& 255 = step.next := by cases step <;> rfl
  have pred : step.next + (-1) = step.next - 1 := by cases step <;> rfl
  have inside : bcond .BGEU (s.regs.get 23) (step.next - 1) = true := by
    rw [h.bound]; cases step <;> decide +kernel
  apply Instruction.link (ops := rv_ops% lower) (by kernel_rfl)
  erw [andi 1 (by exact ok),
    branch (dest := rv_pc% KA.cursorMap [232]) false (by decide +kernel) (by rfl) (by kernel_rfl),
    PadIntegral.load (op := .lbu) h.level (by exact congrArg (· + 104) h.frame),
    Steps.addi step.next (by exact dec),andi step.next (by exact mask),
    Steps.addi (step.next - 1) (by exact pred),
    Segment.store (op := .sb) h.level.1 ⟨_,h.level.2⟩ (step.next.truncate 8)
      (by exact congrArg (· + 104) h.frame),
    branch (dest := slotPC) true (by decide +kernel) (by exact inside) (by kernel_rfl)]
  rfl

theorem updateRun (h : Ready s base child request step) (l : Layout base step)
    {old : PAddr} (prev : Read imageBank s.mem (base + step.offset + 8) 8 old) :
    Early.run slotPC (marked s base step) update imageBank =
      some (testPC,inserted s base child step old) := by
  have top := l.below
  have adj := l.adjacent
  have wrote := Writes.store s.mem (physical (base + 104)) 1 (step.next.truncate 8)
  have tag : Read imageBank (marked s base step).mem (base + step.offset) 8 0 :=
    ⟨h.empty.1,wrote.keep h.empty.2 (.inr (by omega))⟩
  have ptr : Read imageBank (marked s base step).mem (base + step.offset + 8) 8 old :=
    ⟨prev.1,wrote.keep prev.2 (.inr (by omega))⟩
  have first := Writes.store (marked s base step).mem (physical (base + step.offset)) 8 1
  apply Instruction.link (ops := rv_ops% update) (by kernel_rfl)
  erw [Segment.shl step.offset,Segment.add (base + step.offset)
      (by exact congrArg (· + step.offset) h.frame),
    Segment.deref tag,PadIntegral.load (op := .ld) ptr,
    Segment.store (op := .sd) tag.1 ⟨_,tag.2⟩ 1 (by exact BitVec.add_zero _) (by exact h.active),
    Segment.store (op := .sd) ptr.1 (first.has ⟨_,ptr.2⟩) child (by rfl) (by exact h.ptr),
    branch (dest := rv_pc% KA.cursorMap [95]) false (by decide +kernel) (by rfl) (by kernel_rfl),
    Steps.jump testPC]
  rfl

theorem post (h : Ready s base child request step) (l : Layout base step) (old : PAddr) :
    Post s (result s base child step old) base child step := by
  obtain ⟨_,prev⟩ := h.stale
  have top := l.below
  have adj := l.adjacent
  have wrote := Writes.store s.mem (physical (base + 104)) 1 (step.next.truncate 8)
  let slot := base + step.offset
  let m := (marked s base step).mem
  have tag := Writes.store m (physical slot) 8 1
  have ptr := Writes.store (put (physical slot) 8 1 m) (physical (slot + 8)) 8 child
  have guard : Writes m (result s base child step old).mem (physical slot) 16 := by
    exact (tag.widen (x := physical slot) (k := 16) (Nat.le_refl _) (by omega)).trans
      (ptr.widen (by unfold slot; omega) (by unfold slot; omega))
  refine ⟨rfl,⟨h.level.1,guard.keep (Allocation.same ⟨_,h.level.2⟩ _) (.inl top)⟩,
    ⟨h.empty.1,ptr.keep (Allocation.same (wrote.has ⟨_,h.empty.2⟩) 1) (.inr ?_)⟩,
    ⟨prev.1,Allocation.same (tag.has (wrote.has ⟨_,prev.2⟩)) child⟩,⟨_,wrote,guard⟩,?_⟩
  · unfold slot; omega
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d⟩ := hk
  simp only [result,inserted,marked,State.set,RegMap.get,RegMap.set,ite_eq_right a,
    ite_eq_right b,ite_eq_right c,ite_eq_right d]

theorem testRun (h : Ready s base child request step) (l : Layout base step) (old : PAddr) :
    Early.run testPC (inserted s base child step old) test imageBank =
      some ((if request = step.next then leafPC else Down.comparePC),
        result s base child step old) := by
  have level : Read imageBank (inserted s base child step old).mem (base + 104) 1
      (step.next.truncate 8) := (post h l old).level
  have exactLevel : Load.lbu.extend (step.next.truncate 8) = step.next := by
    cases step <;> rfl
  have mask : step.next &&& 255 = step.next := by cases step <;> rfl
  have cmp : bcond .BNE (s.regs.get 21) step.next = decide (request ≠ step.next) := by
    apply Bool.eq_iff_iff.mpr
    rw [h.want,bcond,bne_iff_ne,decide_eq_true_eq]
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [PadIntegral.load (op := .lbu) level (by exact congrArg (· + 104) h.frame),
    exactLevel,andi step.next (by exact mask),
    branch (dest := Down.comparePC) (decide (request ≠ step.next)) (by decide +kernel)
      (by exact cmp) (by kernel_rfl)]
  simp only [decide_eq_true_eq,Ne,ite_not]
  rfl

theorem execute (h : Ready s base child request step) (l : Layout base step)
    {old : PAddr} (prev : Read imageBank s.mem (base + step.offset + 8) 8 old) :
    Early.run entry s prefixSites imageBank =
      some ((if request = step.next then leafPC else Down.comparePC),
        result s base child step old) := by
  apply run_chain (run_chain (lowerRun h) (updateRun h l prev))
  exact testRun h l old

theorem jumpRun (s : State) : Early.run leafPC s leaf imageBank = some (Check.entry,s) := by
  apply Instruction.link (ops := rv_ops% leaf) (by kernel_rfl)
  erw [Steps.jump Check.entry]
  rfl

end M0.Runtime.Kspace.Table.DirectMap.Resume
