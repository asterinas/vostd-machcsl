import M0.Runtime.Kspace.Table.DirectMap.PTE.Count.Spec
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large

/-! Test the copied PTE, return the absent-entry variant and reach
the increment block. The variant payload is deliberately untouched. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Count
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

variable {b : BootConfig} {s t u : State} {a record dst pte va pa : PAddr}
    {n : BitVec 16}

open Pool.Transfer.Caller (andi)
open PadIntegral (branch literal)

def tested (s : State) (pte : PAddr) := (s.set 6 pte).set 17 0

def tagged (s : State) (dst : PAddr) : State :=
  ⟨(s.regs.set 16 4).set 10 1,put (physical dst) 1 4 s.mem⟩

def prepared (s : State) (dst pte : PAddr) := tagged (tested s pte) dst

theorem probeRun (entryPtr : s.regs.get 8 = record)
    (old : PadIntegral.Read imageBank s.mem (record + 8) 8 pte) (vacant : pte &&& 1 = 0) :
    Early.run entry s probe imageBank = some (missPC,tested s pte) := by
  apply Instruction.link (ops := rv_ops% probe) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) (x := pte) old (by exact congrArg (· + 8) entryPtr),
    andi 0 (by exact vacant),branch (dest := presentPC) false (by decide +kernel)
      (by rfl) (by kernel_rfl)]
  rfl

theorem resultRun (target : s.regs.get 10 = dst) (present : s.regs.get 11 ≠ 4)
    (legal : Early.legal dst 1 imageBank = true) (dest : Has s.mem (physical dst) 1) :
    Early.run missPC s result imageBank = some (loadPC,tagged s dst) := by
  have skip : bcond .BEQ (s.regs.get 11) 4 = false := by simp [bcond]; exact present
  have ptr : s.regs.get 10 + 0#64 = dst := by rw [BitVec.add_zero,target]
  apply Instruction.link (ops := rv_ops% result) (by kernel_rfl)
  erw [literal 4,Segment.store (op := .sb) legal dest 4 (by exact ptr),
    branch (dest := exitPC) false (by decide +kernel) (by exact skip) (by kernel_rfl),
    literal 1,Steps.jump loadPC]
  rfl

theorem prepareRun (h : Ready b s a record dst pte n) :
    Early.run entry s prepare imageBank = some (loadPC,prepared s dst pte) :=
  Early.run_chain (probeRun h.entryPtr h.old h.vacant)
    (resultRun (s := tested s pte) h.result h.present h.legal h.dest)

theorem Ready.preparedCount (h : Ready b s a record dst pte n) :
    Word (prepared s dst pte).mem (Slot.pa b a 0) 2 n :=
  (Writes.store s.mem (physical dst) 1 4).keep h.count h.apart

end M0.Runtime.Kspace.Table.DirectMap.PTE.Count
