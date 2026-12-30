import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Address
import M0.Runtime.Kspace.Table.DirectMap.Replace.Read.Locate

/-! Recalculate the virtual page number using the level stored
in the cursor. The mask equation connects the new calculation to
any index previously checked by map. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Replace.Read
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {s t u : State} {bank : RamBank} {a base pte va : PAddr} {l : Page} {i : Nat}

def scaled (s : State) (l : Page) :=
  let t := (s.set 13 (l.tag <<< 3)).set 13 l.factor
  t.set 13 (l.factor + 3)

def shifted (s : State) (l : Page) (va : PAddr := direct 0) :=
  (scaled s l).set 13 (Check.shiftedLevel l va)

def readyToLoad (s : State) (a : PAddr) (l : Page) (va : PAddr) (i : Nat) :=
  addressed (indexed (shifted s l va) a i) a i

theorem amountRun (lvl : s.regs.get 19 = l.tag) :
    Early.run amountPC s amount imageBank = some (shiftPC,scaled s l) := by
  have eq : (l.tag <<< 3) + s.regs.get 19 = l.factor := by
    rw [lvl]; rfl
  apply Instruction.link (ops := rv_ops% amount) (by kernel_rfl)
  erw [Segment.shl (l.tag <<< 3) (by exact congrArg (fun x : PAddr => x <<< 3) lvl),
    Segment.add l.factor (by exact eq),Steps.addi (l.factor + 3)]
  rfl

theorem shiftRun {x y : PAddr} (data : s.regs.get 18 = x) (bits : s.regs.get 13 = y) :
    Early.run shiftPC s shift imageBank =
      some (indexPC,s.set 13 (x >>> Sail.BitVec.extractLsb y 5 0)) := by
  apply Instruction.link (ops := rv_ops% shift) (by kernel_rfl)
  erw [Steps.alu (x >>> Sail.BitVec.extractLsb y 5 0) (by
    change s.regs.get 18 >>> Sail.BitVec.extractLsb (s.regs.get 13) 5 0 = _
    rw [data,bits])]
  rfl

theorem selectRunAt (lvl : s.regs.get 19 = l.tag)
    (desc : s.regs.get 11 = Slot.va a 0) (data : s.regs.get 18 = va)
    (aligned : a.toNat % 4096 = 0)
    (bits : Check.shiftedLevel l va &&& 511 = Table.Enter.ord i) (small : i < 512) :
    Early.run amountPC s select imageBank = some (loadPC,readyToLoad s a l va i) := by
  have mask : (shifted s l va).regs.get 13 &&& 511 = Table.Enter.ord i := bits
  have firstPart := Early.run_chain (amountRun lvl)
    (shiftRun (s := scaled s l) (x := va) (y := l.factor + 3) data rfl)
  have lastPart := Early.run_chain (indexRun (s := shifted s l va) (a := a) desc mask)
    (addressRun (s := indexed (shifted s l va) a i)
      (a := a) (i := i) rfl rfl rfl aligned small)
  exact Early.run_chain firstPart lastPart

end M0.Runtime.Kspace.Table.DirectMap.Replace.Read
