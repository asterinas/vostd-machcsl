import M0.Runtime.Kspace.Table.Cursor.New.Interval
import M0.Runtime.Kspace.Table.Cursor.Invoke

/-! Read the saved root descriptor and prepare the masks used to
translate the root and its child between frame numbers and pointers. -/
namespace M0.Runtime.Kspace.Table.Cursor.New
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Pool.Transfer
open PadIntegral (Read)
open PadIntegral (core move literal branch)

variable {s t u : State} {root limit : PAddr} {d : Nat} {m n : Memory}

def accepted (s : State) (limit : PAddr) (d : Nat) := checked (tested s limit d) limit

def opened (s : State) (limit : PAddr) (d : Nat) : State :=
  let t := accepted s limit d
  ⟨(t.regs.set 21 (level limit)).set 10 0,put (physical (sp d + 8)) 8 (Stack.addr d + 208) t.mem⟩

def upperMask : PAddr := 0xfffffffffff00000

def prepared (s : State) (root limit : PAddr) (d : Nat) :=
  let t := opened s limit d
  let t := ((t.set 11 (Slot.va root 0)).set 26 (-1)).set 12 (-4096)
  let t := ((t.set 13 upperMask).set 15 1).set 25 Setup.metaBase
  (t.set 26 (direct 0)).set 12 indexMask

def cached (s : State) (root limit : PAddr) (d : Nat) : State :=
  let t := prepared s root limit d
  let r := (t.regs.set 11 (Slot.va root 0 >>> 6)).set 15 descriptorBias
  let r := (r.set 11 (Pool.Finish.Drop.offset root)).set 23 Setup.ppnMask
  ⟨r,put (physical (sp d + 40)) 8 indexMask t.mem⟩

theorem handleRun (h : Ready s root limit d) :
    Early.run handlePC (accepted s limit d) handle imageBank =
      some (rootPC,opened s limit d) := by
  have slot := h.layout.slot 8
  have space := (testedEdits h).has (h.space slot.1.2)
  apply Instruction.link (ops := rv_ops% handle) (by kernel_rfl)
  erw [move (level limit) (by exact h.order),
    Segment.store (op := .sd) (va := sp d + 8) slot.1.1 space (Stack.addr d + 208)
      (by rfl) (by exact h.result),literal 0]
  rfl

theorem rootWord (h : Ready s root limit d) :
    Read imageBank (opened s limit d).mem (Stack.addr d) 8 (Slot.va root 0) := by
  have endAt := h.layout.base
  have start := h.room.base
  have slot := h.layout.slot 8
  have base : (physical (sp d + 8)).toNat = initStackPA.toNat + (d-240 + 8) := slot.2
  have cut := h.depth
  have word := (testedEdits h).keep h.frame (.inl (by rw [endAt,start.2]))
  exact ⟨start.1.1,(Writes.store (tested s limit d).mem (physical (sp d + 8)) 8 (Stack.addr d + 208)).keep word (.inl (by rw [start.2]; omega))⟩

theorem rootRun (h : Ready s root limit d) :
    Early.run rootPC (opened s limit d) rootOps imageBank =
      some (savePC,prepared s root limit d) := by
  have baseWord : (-1 : PAddr) <<< 45 = Setup.metaBase := by decide +kernel
  have base : (-1 : PAddr) <<< 47 = direct 0 := by decide +kernel
  apply Instruction.link (ops := rv_ops% rootOps) (by kernel_rfl)
  erw [Segment.deref (rootWord h) (by exact h.table),literal (-1),
    core 12 (-4096),core 13 upperMask,literal 1,
    Segment.shl Setup.metaBase (by exact baseWord),Segment.shl (direct 0) (by exact base),
    Segment.shr indexMask]
  rfl

theorem openSpace (h : Ready s root limit d) : Walk.StackSpace (opened s limit d).mem :=
  fun hit => (Writes.store (accepted s limit d).mem (physical (sp d + 8)) 8
    (Stack.addr d + 208)).has ((testedEdits h).has (h.space hit))

theorem cacheRun (h : Ready s root limit d) :
    Early.run savePC (prepared s root limit d) save imageBank =
      some (biasPC,cached s root limit d) := by
  have slot := h.layout.slot 40
  have offset : (Slot.va root 0 >>> 6) <<< 12 = Pool.Finish.Drop.offset root := by
    rw [show Slot.va root 0 = Unused.cursor root from BitVec.add_zero _]
    rfl
  have mask : upperMask >>> 8 = Setup.ppnMask := by decide +kernel
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [Segment.store (op := .sd) (va := sp d + 40) slot.1.1
      (openSpace h slot.1.2) indexMask,
    Segment.shr (Slot.va root 0 >>> 6),Segment.shl descriptorBias,
    Segment.shl (Pool.Finish.Drop.offset root) (by exact offset),
    Segment.shr Setup.ppnMask (by exact mask)]
  rfl

end M0.Runtime.Kspace.Table.Cursor.New
