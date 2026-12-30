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

variable {s t u : State} {b : BootConfig} {a root child limit va : PAddr}
    {out : Output} {d : Nat}

open PadIntegral (literal branch)
variable {l : Page}

def selectedState (s : State) (l : Page) (d : Nat) :=
  let t := (s.set 21 (l.tag + (-1))).set 10 3
  (t.set 10 (slotOffset l)).set 10 (guardAt l d)

def exposed (s : State) (a : PAddr) (l : Page) (va : PAddr) :=
  let t := ((s.set 11 1).set 11 va).set 10 (Slot.va a 0)
  t.set 20 (l.factor + 3)

def located (s : State) (a : PAddr) (l : Page) (d : Nat) (va : PAddr) :=
  (exposed (selectedState s l d) a l va).set 11 (shiftedLevel l va)

theorem selectRun (h : ReadyFor s l d) :
    Early.run entry s select imageBank = some (readPC,selectedState s l d) := by
  have base : slotOffset l + s.regs.get 8 = guardAt l d := by
    rw [h.cursor,BitVec.add_comm]; rfl
  apply Instruction.link (ops := rv_ops% select) (by kernel_rfl)
  erw [Steps.addi (l.tag + (-1)) (by exact congrArg (· + (-1)) h.level),
    literal 3,branch (dest := rv_pc% KA.cursorMap [314]) false (by decide +kernel)
      (by exact validLevel l) (by kernel_rfl),
    Segment.shl (slotOffset l),Segment.add (guardAt l d) (by exact base)]
  rfl

theorem readRun (ptrAt : s.regs.get 10 = guardAt l d)
    (cursor : s.regs.get 8 = Stack.addr d + 48) (factor : s.regs.get 20 = l.factor)
    (obj : Guard s.mem a d l va) :
    Early.run readPC s read imageBank = some (shiftPC,exposed s a l va) := by
  apply Instruction.link (ops := rv_ops% read) (by kernel_rfl)
  erw [Segment.deref obj.active (by exact ptrAt),branch (dest := rv_pc% KA.cursorMap [272]) false
      (by decide +kernel) (by rfl) (by kernel_rfl),
    PadIntegral.load (op := .ld) (x := va) obj.start (by exact congrArg (· + 80) cursor),
    PadIntegral.load (op := .ld) (x := Slot.va a 0) obj.descriptor (by exact congrArg (· + 8) ptrAt),
    Steps.addi (l.factor + 3) (by exact congrArg (· + 3) factor)]
  rfl

theorem shiftRun {x y : PAddr} (data : s.regs.get 11 = x) (order : s.regs.get 20 = y) :
    Early.run shiftPC s shift imageBank =
      some (indexPC,s.set 11 (x >>> Sail.BitVec.extractLsb y 5 0)) := by
  apply Instruction.link (ops := rv_ops% shift) (by kernel_rfl)
  erw [Steps.alu (x >>> Sail.BitVec.extractLsb y 5 0) (by
    change s.regs.get 11 >>> Sail.BitVec.extractLsb (s.regs.get 20) 5 0 = _
    rw [data,order])]
  rfl

theorem setupRun (h : ReadyFor s l d) (obj : Guard s.mem a d l va) :
    Early.run entry s setup imageBank = some (indexPC,located s a l d va) := by
  have got := readRun (s := selectedState s l d) (d := d) (l := l)
    (a := a) rfl h.cursor h.factor obj
  exact Early.run_chain (Early.run_chain (selectRun h) got)
    (shiftRun (s := exposed (selectedState s l d) a l va) (x := va)
      (y := l.factor + 3) rfl rfl)

end M0.Runtime.Kspace.Table.DirectMap.Check
