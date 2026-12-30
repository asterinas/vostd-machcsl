import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Spec
import M0.Runtime.Kspace.Table.DirectMap.Enter.Bounds

/-! Select the active guard and retain the return pointer. A present
guard has a readable tag, a frame descriptor and the cursor VA. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Cursor.New.Pack (selected)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {s t u : State} {bank : RamBank} {a base limit pte va : PAddr} {d : Nat}

open PadIntegral (move literal branch)

def located (s : State) (limit base : PAddr) :=
  let t := ((s.set 19 (Cursor.level limit)).set 13 (Cursor.level limit + (-1))).set 11 3
  let t := (t.set 8 (s.regs.get 10)).set 10 (Check.offset limit)
  t.set 10 (base + Check.offset limit)

def fetched (s : State) (a : PAddr) (va : PAddr := direct 0) :=
  ((s.set 11 1).set 18 va).set 11 (Slot.va a 0)

theorem locateRun (h : Ready s a limit d base va) :
    Early.run entry s locate imageBank = some (guardPC,located s limit base) := by
  have good : bcond .BLTU 3 (Cursor.level limit + (-1)) = false := by
    unfold Cursor.level
    split <;> decide +kernel
  have scale : (Cursor.level limit + (-1)) <<< 4 = Check.offset limit := by
    unfold Cursor.level Check.offset selected
    split <;> decide +kernel
  have add : Check.offset limit + s.regs.get 9 = base + Check.offset limit := by
    rw [h.cursor,BitVec.add_comm]
  apply Instruction.link (ops := rv_ops% locate) (by kernel_rfl)
  erw [PadIntegral.load (op := .lbu) h.object.level (by exact congrArg (· + 104) h.base),
    DirectMap.Enter.firstByte,DirectMap.Enter.firstTag,
    Steps.addi (Cursor.level limit + (-1)),literal 3,
    branch (dest := rv_pc% KA.replaceEntry [102]) false (by decide +kernel) (by exact good)
      (by kernel_rfl),
    PadIntegral.move (s.regs.get 10),Segment.shl (Check.offset limit) (by exact scale),
    Segment.add (base + Check.offset limit) (by exact add)]
  rfl

theorem fetchRun (cursor : s.regs.get 9 = base)
    (ptr : s.regs.get 10 = base + Check.offset limit)
    (obj : Cursor.New.Return.Object s.mem a limit d base va) :
    Early.run guardPC s fetch imageBank = some (amountPC,fetched s a va) := by
  have below : selected limit < 4 := by unfold selected; split <;> decide
  have live := obj.tag _ below
  rw [Cursor.New.Pack.active,ite_eq_left rfl] at live
  have off : s.regs.get 10 + 8 = base + BitVec.ofNat 64 (16 * selected limit + 8) := by
    rw [ptr,Check.offset,BitVec.add_assoc,BitVec.ofNat_add]; rfl
  apply Instruction.link (ops := rv_ops% fetch) (by kernel_rfl)
  erw [Segment.deref live (by exact ptr),branch (dest := rv_pc% KA.replaceEntry [91]) false
    (by decide +kernel) (by rfl) (by kernel_rfl),
    PadIntegral.load (op := .ld) (x := va) obj.start (by exact congrArg (· + 80) cursor),
    PadIntegral.load (op := .ld) (x := Slot.va a 0) obj.guard (by exact off)]
  rfl

theorem setupRun (h : Ready s a limit d base va) :
    Early.run entry s setup imageBank = some (amountPC,fetched (located s limit base) a va) :=
  Early.run_chain (locateRun h) (fetchRun (s := located s limit base)
    (a := a) (base := base) (d := d) (limit := limit) h.cursor rfl h.object)

end M0.Runtime.Kspace.Table.DirectMap.Replace.Read
