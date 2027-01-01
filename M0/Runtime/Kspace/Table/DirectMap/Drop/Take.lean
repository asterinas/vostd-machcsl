import M0.Runtime.Kspace.Table.DirectMap.Drop.Push

/-! Move the outer guard out of the cursor. The descriptor
pointer survives the tag store. The alignment mask is exactly the
one used by the lock acquisition code for the same subtree. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.New
open PadIntegral (Read)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u : State} {a limit ra : PAddr} {d i : Nat} {m n : Memory}

open PadIntegral (literal branch)

variable {g : Pack.Guard} {lo hi : PAddr}

def loaded (s : State) (d : Nat) (a : PAddr) (g : Pack.Guard) : State :=
  let t := (s.set 12 (slotIndex g <<< 4)).set 12 (tag d g.index)
  ⟨((t.regs.set 13 1).set 14 (Slot.va a 0)),taken s.mem d g⟩

def sized (s : State) (rank : PAddr) :=
  let t := (s.set 11 (Cursor.Lock.countAt rank)).set 12 (Cursor.Lock.countAt rank <<< 3)
  let t := (t.set 11 (Cursor.Lock.timesNineAt rank)).set 11 (Cursor.Lock.timesNineAt rank + 55)
  (t.set 11 (Cursor.Lock.amountAt rank)).set 12 52

def boundsLoaded (s : State) (lo hi : PAddr) :=
  ((s.set 12 lo).set 15 (-4096)).set 13 hi

def prepared (s : State) (d : Nat) (a : PAddr) (g : Pack.Guard) (lo hi : PAddr) :=
  boundsLoaded (sized (loaded s d a g) g.level) lo hi

theorem takeRun (cursor : s.regs.get 10 = base d) (level : s.regs.get 12 = slotIndex g)
    (v : View s.mem d a g lo hi) :
    Early.run takePC s take imageBank = some (sizePC,loaded s d a g) := by
  have old := v.active
  have addr : (slotIndex g <<< 4) + s.regs.get 10 = tag d g.index := by
    rw [cursor,BitVec.add_comm,(degree g).2.2.2.2.2]
    rfl
  apply Instruction.link (ops := rv_ops% take) (by kernel_rfl)
  erw [Segment.shl (slotIndex g <<< 4) (by exact congrArg (fun v : PAddr => v <<< (4 : Nat)) level),
    Segment.add (tag d g.index) (by exact addr),
    Segment.deref (va := tag d g.index) (x := 1) old,
    PadIntegral.load (op := .ld) (x := Slot.va a 0) v.descriptor (by rfl),
    Segment.store (op := .sd) (va := tag d g.index) old.1 ⟨_,old.2⟩ 0
      (by exact BitVec.add_zero _),
    branch (dest := absentPC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
  rfl

theorem sizeRun (level : s.regs.get 11 = g.level) :
    Early.run sizePC s sizeSites imageBank = some (rangePC,sized s g.level) := by
  have legal : bcond .BGEU (Cursor.Lock.amountAt g.level) 52 = false := by
    rcases g.cases with rfl|rfl|rfl|rfl <;> decide +kernel
  apply Instruction.link (ops := rv_ops% sizeSites) (by kernel_rfl)
  erw [Steps.addi (Cursor.Lock.countAt g.level) (by exact congrArg (· + 1) level),
    Segment.shl (Cursor.Lock.countAt g.level <<< 3),Segment.add (Cursor.Lock.timesNineAt g.level),
    Steps.addi (Cursor.Lock.timesNineAt g.level + 55),
    Pool.Transfer.Caller.andi (Cursor.Lock.amountAt g.level) (by rfl),literal 52,
    branch (dest := past) false (by decide +kernel) (by exact legal) (by kernel_rfl)]
  rfl

theorem rangeRun (cursor : s.regs.get 10 = base d)
    (start : Read imageBank s.mem (base d + 88) 8 lo)
    (stop : Read imageBank s.mem (base d + 96) 8 hi) :
    Early.run rangePC s load imageBank = some (shiftPC,boundsLoaded s lo hi) := by
  apply Instruction.link (ops := rv_ops% load) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) (x := lo) start (by exact congrArg (· + 88) cursor),
    PadIntegral.core 15 (-4096),
    PadIntegral.load (op := .ld) (x := hi) stop (by exact congrArg (· + 96) cursor)]
  rfl

theorem takeGuard (h : ReadyAt s d a g lo hi) (p : Primed s t d g) :
    Early.run takePC t (take ++ (sizeSites ++ load)) imageBank =
      some (shiftPC,prepared t d a g lo hi) := by
  have view : View t.mem d a g lo hi := by rw [p.mem]; exact h.afterErase
  have loadPath := takeRun p.cursor p.index view
  have scalePath := sizeRun (s := loaded t d a g) (g := g) p.level
  have mem : (sized (loaded t d a g) g.level).mem = finalMem s d g := by
    change taken t.mem d g = _
    rw [p.mem]
    rfl
  have last := rangeRun (s := sized (loaded t d a g) g.level) (d := d)
    (lo := lo) (hi := hi) p.cursor
    (by rw [mem]; exact h.range 88 h.view.beginAt)
    (by rw [mem]; exact h.range 96 h.view.stop)
  exact Early.run_chain loadPath (Early.run_chain scalePath last)

end M0.Runtime.Kspace.Table.DirectMap.Drop
