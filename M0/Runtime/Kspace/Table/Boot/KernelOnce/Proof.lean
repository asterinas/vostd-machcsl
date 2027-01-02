import M0.Runtime.Kspace.Table.Boot.KernelOnce.Acquire

/-! The winner of the LR/SC loop stores a root descriptor pointer.
A release fence precedes the final byte store. No page-table word or
reference count is accessed on this branch. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelOnce
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Pool.Transfer (Slots)
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {s t u : State} {d : Nat} {va pa ra value : PAddr}

def released (s : State) (d : Nat) (va pa value : PAddr) : State :=
  let u := acquired s d va pa
  let r := ((u.regs.set 16 0).set 8 value).set 11 2
  ⟨r,put (pa+8) 1 2 (put pa 8 value u.mem)⟩

def finished (s : State) (d : Nat) (va pa value : PAddr) : State :=
  let t := released s d va pa value
  ⟨Callee.Epilogue.result slots s.regs t.regs,t.mem⟩

theorem written (h : Ready s d va pa value ra) :
    Writes (prepared s d va).mem (released s d va pa value).mem pa 12 := by
  have pos := h.cells.offset
  exact ((Writes.store _ (pa+8) 4 1).widen (by omega) (by omega)).trans
    (((Writes.store _ pa 8 value).widen (by omega) (by omega)).trans
      ((Writes.store _ (pa+8) 1 2).widen (by omega) (by omega)))

theorem writable (h : Ready s d va pa value ra) :
    Has (acquired s d va pa).mem pa 8 ∧
      Has (put pa 8 value (acquired s d va pa).mem) (pa+8) 1 := by
  have shape := (pushed h).toShape.trans (Shape.put _ (pa+8) 4 1)
  exact ⟨shape.has h.slot,(shape.trans (Shape.put _ pa 8 value)).has
    (Segment.narrow ⟨_,h.zero⟩ (by decide))⟩

theorem published (h : Ready s d va pa value ra) :
    Published s.mem (released s d va pa value).mem d pa value :=
  ⟨other (same (writable h).1 value) (.inr (by rw [h.cells.offset])) 2,
    same (writable h).2 2,_,pushed h,written h⟩

private def storePC := rv_pc% KA.kernelTableSlow [20]
private def bytePC := rv_pc% KA.kernelTableSlow [23]
private def select := rv_sites% KA.tableOnceSnapshot [publishPC,storePC]
private def installValue := rv_sites% KA.tableOnceSnapshot [storePC,bytePC]
private def installFlag := rv_sites% KA.tableOnceSnapshot [bytePC,rv_pc% KA.kernelTableSlow [25]]

private def chosen (s : State) (value : PAddr) := (s.set 16 0).set 8 value

private def staged (s : State) (pa value : PAddr) : State :=
  ⟨s.regs.set 11 2,put pa 8 value s.mem⟩

theorem selectRun (h : Ready s d va pa value ra) :
    Early.run publishPC (acquired s d va pa) select imageBank =
      some (storePC,chosen (acquired s d va pa) value) := by
  apply Instruction.link (ops := rv_ops% select) (by kernel_rfl)
  erw [PadIntegral.core 16 0,PadIntegral.move value (by exact h.payload)]
  kernel_rfl

theorem valueRun (h : Ready s d va pa value ra) :
    Early.run storePC (chosen (acquired s d va pa) value) installValue imageBank =
      some (bytePC,staged (chosen (acquired s d va pa) value) pa value) := by
  have slot : Has (acquired s d va pa).mem (physical va) 8 := by
    rw [h.cells.translated]; exact (writable h).1
  apply Instruction.link (ops := rv_ops% installValue) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := va) h.cells.data slot value
    (by change s.regs.get 10 + 0#64 = _; rw [BitVec.add_zero,h.arg]) (by kernel_rfl),
    PadIntegral.literal 2]
  rw [h.cells.translated]
  kernel_rfl

theorem flagRun (h : Ready s d va pa value ra) :
    Early.run bytePC (staged (chosen (acquired s d va pa) value) pa value) installFlag imageBank =
      some (restorePC,released s d va pa value) := by
  have slot := (writable h).2
  rw [← h.cells.status] at slot
  apply Instruction.link (ops := rv_ops% installFlag) (by kernel_rfl)
  erw [Segment.store (op := .sb) (va := va+8) h.cells.flag slot 2
    (by exact congrArg (·+8) h.arg)]
  rw [h.cells.status]
  kernel_rfl

theorem publishRun (h : Ready s d va pa value ra) :
    Early.run publishPC (acquired s d va pa) publish imageBank =
      some (restorePC,released s d va pa value) :=
  Early.run_chain (selectRun h) (Early.run_chain (valueRun h) (flagRun h))

theorem saved (h : Ready s d va pa value ra) :
    ∀ c ∈ slots, Read imageBank (released s d va pa value).mem
      (frame d + c.2.signExtend 64) 8 (s.regs.get c.1) := by
  have area := h.room.area
  have saved := StackStores.spill s.regs (frame d) slots h.space area.ready area.apart
    (by decide +kernel)
  intro c hit
  have place := of_decide_eq_true (List.all_eq_true.mp area.bounds _ (List.mem_map_of_mem hit))
  refine ⟨(saved c hit).1,(written h).keep (saved c hit).2 (.inr ?_)⟩
  exact Nat.le_trans place.2 (Nat.le_trans (Nat.le_of_eq h.room.endAt)
    (Nat.le_trans (Nat.add_le_add_left h.room.upper _) h.cells.above))

theorem restoreRun (h : Ready s d va pa value ra) :
    Early.run restorePC (released s d va pa value) restore imageBank =
      some (ra,finished s d va pa value) := by
  apply Callee.Epilogue.run (slots := slots) (size := 64) (r := s.regs)
    (q := (released s d va pa value).regs) (by kernel_rfl) (saved h) _ h.caller
  change frame d + BitVec.ofNat 64 64 = _
  rw [h.stack,frame,Stack.plus,Nat.sub_add_cancel h.room.lower]

theorem post (h : Ready s d va pa value ra) : Post s (finished s d va pa value) d pa value := by
  refine ⟨published h,?_⟩
  intro k hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end M0.Runtime.Kspace.Table.Boot.KernelOnce
