import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Spec
import M0.Runtime.Kspace.Table.DirectMap.Enter.Bounds

/-! Select the active guard and retain the return pointer. A present
guard has a readable tag, a frame descriptor and the cursor VA. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {s t u : State} {bank : RamBank} {a base pte va : PAddr} {l : Page} {i : Nat}

open PadIntegral (move literal branch)

def located (s : State) (l : Page) (base : PAddr) :=
  let t := ((s.set 19 (l.tag)).set 13 (l.tag + (-1))).set 11 3
  let t := (t.set 8 (s.regs.get 10)).set 10 (Check.slotOffset l)
  t.set 10 (base + Check.slotOffset l)

def fetched (s : State) (a : PAddr) (va : PAddr := direct 0) :=
  ((s.set 11 1).set 18 va).set 11 (Slot.va a 0)

theorem locateRun (h : Ready s a l base va) :
    Early.run entry s locate imageBank = some (guardPC,located s l base) := by
  have add : Check.slotOffset l + s.regs.get 9 = base + Check.slotOffset l := by
    rw [h.cursor,BitVec.add_comm]
  apply Instruction.link (ops := rv_ops% locate) (by kernel_rfl)
  erw [PadIntegral.load (op := .lbu) h.level (by exact congrArg (· + 104) h.ref),
    Steps.addi (l.tag + (-1)),literal 3,
    branch (dest := rv_pc% KA.replaceEntry [102]) false (by decide +kernel) (by exact Check.validLevel l)
      (by kernel_rfl),
    PadIntegral.move (s.regs.get 10),Segment.shl (Check.slotOffset l),
    Segment.add (base + Check.slotOffset l) (by exact add)]
  rfl

theorem fetchRun (cursor : s.regs.get 9 = base)
    (ptr : s.regs.get 10 = base + Check.slotOffset l)
    (obj : Check.Fields s.mem a base l va) :
    Early.run guardPC s fetch imageBank = some (amountPC,fetched s a va) := by
  apply Instruction.link (ops := rv_ops% fetch) (by kernel_rfl)
  erw [Segment.deref obj.active (by exact ptr),branch (dest := rv_pc% KA.replaceEntry [91]) false
    (by decide +kernel) (by rfl) (by kernel_rfl),
    PadIntegral.load (op := .ld) (x := va) obj.start (by exact congrArg (· + 80) cursor),
    PadIntegral.load (op := .ld) (x := Slot.va a 0) obj.descriptor
      (by exact congrArg (· + 8) ptr)]
  rfl

theorem setupRun (h : Ready s a l base va) :
    Early.run entry s setup imageBank = some (amountPC,fetched (located s l base) a va) :=
  Early.run_chain (locateRun h) (fetchRun (s := located s l base)
    (a := a) (base := base) (l := l) h.cursor rfl h.guard)

end M0.Runtime.Kspace.Table.DirectMap.Replace.Read
