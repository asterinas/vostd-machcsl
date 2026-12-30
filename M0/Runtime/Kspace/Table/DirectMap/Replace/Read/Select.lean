import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Address
import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Locate

/-! Recalculate the virtual page number using the level stored
in the cursor. Check.masked connects the new calculation to the
index previously checked by map. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Cursor.New.Pack (selected)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {s t u : State} {bank : RamBank} {a base limit pte : PAddr} {d : Nat}

def scaled (s : State) (limit : PAddr) :=
  let t := (s.set 13 ((first limit).tag <<< 3)).set 13 (first limit).factor
  t.set 13 (Check.amount limit)

def shifted (s : State) (limit : PAddr) :=
  (scaled s limit).set 13 (Check.shifted limit)

def readyToLoad (s : State) (a limit : PAddr) :=
  addressed (indexed (shifted s limit) a (Check.idx limit)) a (Check.idx limit)

theorem amountRun (lvl : s.regs.get 19 = Cursor.level limit) :
    Early.run amountPC s amount imageBank = some (shiftPC,scaled s limit) := by
  rw [← DirectMap.Enter.firstTag] at lvl
  have eq : ((first limit).tag <<< 3) + s.regs.get 19 = (first limit).factor := by
    rw [lvl]; rfl
  apply Instruction.link (ops := rv_ops% amount) (by kernel_rfl)
  erw [Segment.shl ((first limit).tag <<< 3) (by exact congrArg (fun x : PAddr => x <<< 3) lvl),
    Segment.add (first limit).factor (by exact eq),Steps.addi (Check.amount limit)]
  rfl

theorem shiftRun {x y : PAddr} (data : s.regs.get 18 = x) (bits : s.regs.get 13 = y) :
    Early.run shiftPC s shift imageBank =
      some (indexPC,s.set 13 (x >>> Sail.BitVec.extractLsb y 5 0)) := by
  apply Instruction.link (ops := rv_ops% shift) (by kernel_rfl)
  erw [Steps.alu (x >>> Sail.BitVec.extractLsb y 5 0) (by
    change s.regs.get 18 >>> Sail.BitVec.extractLsb (s.regs.get 13) 5 0 = _
    rw [data,bits])]
  rfl

theorem within (limit : PAddr) : Check.idx limit < 512 := by
  unfold Check.idx; split <;> decide

theorem selectRun (lvl : s.regs.get 19 = Cursor.level limit)
    (desc : s.regs.get 11 = Slot.va a 0) (data : s.regs.get 18 = direct 0)
    (aligned : a.toNat % 4096 = 0) :
    Early.run amountPC s select imageBank = some (loadPC,readyToLoad s a limit) := by
  have mask : (shifted s limit).regs.get 13 &&& 511 = Table.Enter.ord (Check.idx limit) :=
    Check.masked limit
  have firstPart := Early.run_chain (amountRun lvl)
    (shiftRun (s := scaled s limit) (x := direct 0) (y := Check.amount limit) data rfl)
  have lastPart := Early.run_chain (indexRun (s := shifted s limit) (a := a) desc mask)
    (addressRun (s := indexed (shifted s limit) a (Check.idx limit))
      (a := a) (i := Check.idx limit) rfl rfl rfl aligned (within limit))
  exact Early.run_chain firstPart lastPart

end M0.Runtime.Kspace.Table.DirectMap.Replace.Read
