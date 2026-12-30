import M0.Runtime.Kspace.Table.DirectMap.Check.Spec
import M0.Runtime.Kspace.Table.Cursor.New.Push
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic

/-! The selected tag was set by Cursor::new. The drop or missing
guard path cannot be reached. Extract only the fields used by map. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Check
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open PadIntegral (Read)
open Cursor (wide)
open Replenish.Cycle (Output)

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {s t u : State} {b : BootConfig} {a root child limit : PAddr}
    {out : Output} {d : Nat}

open PadIntegral (literal branch)
open Cursor.New.Pack (selected)

def offset (limit : PAddr) := BitVec.ofNat 64 (16 * selected limit)
def guardVA (limit : PAddr) (d : Nat) := Stack.addr d + 48 + offset limit

def selectedState (s : State) (limit : PAddr) (d : Nat) :=
  let t := (s.set 21 (Cursor.level limit + (-1))).set 10 3
  (t.set 10 (offset limit)).set 10 (guardVA limit d)

def exposed (s : State) (a limit : PAddr) :=
  let t := ((s.set 11 1).set 11 (direct 0)).set 10 (Slot.va a 0)
  t.set 20 (amount limit)

def shifted (limit : PAddr) := direct 0 >>> Sail.BitVec.extractLsb (amount limit) 5 0
def located (s : State) (a limit : PAddr) (d : Nat) :=
  (exposed (selectedState s limit d) a limit).set 11 (shifted limit)

theorem selectRun (h : Ready s limit d) :
    Early.run entry s select imageBank = some (readPC,selectedState s limit d) := by
  have good : bcond .BLTU 3 (Cursor.level limit + (-1)) = false := by
    unfold Cursor.level; split <;> decide +kernel
  have scale : (Cursor.level limit + (-1)) <<< 4 = offset limit := by
    unfold Cursor.level offset selected; split <;> decide +kernel
  have base : offset limit + s.regs.get 8 = guardVA limit d := by
    rw [h.cursor,BitVec.add_comm]; rfl
  apply Instruction.link (ops := rv_ops% select) (by kernel_rfl)
  erw [Steps.addi (Cursor.level limit + (-1)) (by exact congrArg (· + (-1)) h.level),
    literal 3,branch (dest := rv_pc% KA.cursorMap [314]) false (by decide +kernel)
      (by exact good) (by kernel_rfl),
    Segment.shl (offset limit) (by exact scale),Segment.add (guardVA limit d) (by exact base)]
  rfl

theorem readRun (ptrAt : s.regs.get 10 = guardVA limit d)
    (cursor : s.regs.get 8 = Stack.addr d + 48) (factor : s.regs.get 20 = (first limit).factor)
    (obj : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48)) :
    Early.run readPC s read imageBank = some (shiftPC,exposed s a limit) := by
  have below : selected limit < 4 := by unfold selected; split <;> decide
  have live := obj.tag _ below
  rw [Cursor.New.Pack.active,ite_eq_left rfl] at live
  have ptr : s.regs.get 10 + 8 =
      Stack.addr d + 48 + BitVec.ofNat 64 (16 * selected limit + 8) := by
    rw [ptrAt,guardVA,offset,BitVec.add_assoc,BitVec.ofNat_add]; rfl
  apply Instruction.link (ops := rv_ops% read) (by kernel_rfl)
  erw [Segment.deref live (by exact ptrAt),branch (dest := rv_pc% KA.cursorMap [272]) false
      (by decide +kernel) (by rfl) (by kernel_rfl),
    PadIntegral.load (op := .ld) (x := direct 0) obj.start (by exact congrArg (· + 80) cursor),
    PadIntegral.load (op := .ld) (x := Slot.va a 0) obj.guard (by exact ptr),
    Steps.addi (amount limit) (by exact congrArg (· + 3) factor)]
  rfl

theorem shiftRun {x y : PAddr} (data : s.regs.get 11 = x) (order : s.regs.get 20 = y) :
    Early.run shiftPC s shift imageBank =
      some (indexPC,s.set 11 (x >>> Sail.BitVec.extractLsb y 5 0)) := by
  apply Instruction.link (ops := rv_ops% shift) (by kernel_rfl)
  erw [Steps.alu (x >>> Sail.BitVec.extractLsb y 5 0) (by
    change s.regs.get 11 >>> Sail.BitVec.extractLsb (s.regs.get 20) 5 0 = _
    rw [data,order])]
  rfl

theorem setupRun (h : Ready s limit d)
    (obj : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48)) :
    Early.run entry s setup imageBank = some (indexPC,located s a limit d) := by
  have got := readRun (s := selectedState s limit d) (d := d) (limit := limit)
    (a := a) rfl h.cursor h.factor obj
  exact Early.run_chain (Early.run_chain (selectRun h) got)
    (shiftRun (s := exposed (selectedState s limit d) a limit) (x := direct 0)
      (y := amount limit) rfl rfl)

end M0.Runtime.Kspace.Table.DirectMap.Check
