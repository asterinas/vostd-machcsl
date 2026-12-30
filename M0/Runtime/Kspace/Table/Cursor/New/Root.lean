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

variable {source rank lo hi : PAddr}

/-- Arguments consumed by the prologue and root lookup. They are
independent of the direct-map caller and its choice of return PC. -/
structure Request (s : State) (root : PAddr) (d : Nat) (source rank lo hi : PAddr) : Prop
    extends CheckArgs s d source rank lo hi where
  result : s.regs.get 10 = Stack.addr d + 208
  table : s.regs.get 11 = Stack.addr d
  frame : Word s.mem (physical (Stack.addr d)) 8 (Slot.va root 0)
  page : root.toNat % 4096 = 0

theorem Ready.request (h : Ready s root limit d) :
    Request s root d Cursor.location (level limit) (direct 0) (direct limit) :=
  ⟨h.checkArgs,h.result,h.table,h.frame,h.aligned⟩

def accepted (s : State) (d : Nat) (source rank lo hi : PAddr) :=
  checked (testing s d source rank) lo hi

def opened (s : State) (d : Nat) (source rank lo hi : PAddr) : State :=
  let t := accepted s d source rank lo hi
  ⟨(t.regs.set 21 rank).set 10 0,put (physical (sp d + 8)) 8 (Stack.addr d + 208) t.mem⟩

def upperMask : PAddr := 0xfffffffffff00000

def prepared (s : State) (root : PAddr) (d : Nat) (source rank lo hi : PAddr) :=
  let t := opened s d source rank lo hi
  let t := ((t.set 11 (Slot.va root 0)).set 26 (-1)).set 12 (-4096)
  let t := ((t.set 13 upperMask).set 15 1).set 25 Setup.metaBase
  (t.set 26 (direct 0)).set 12 indexMask

def cached (s : State) (root : PAddr) (d : Nat) (source rank lo hi : PAddr) : State :=
  let t := prepared s root d source rank lo hi
  let r := (t.regs.set 11 (Slot.va root 0 >>> 6)).set 15 descriptorBias
  let r := (r.set 11 (Pool.Finish.Drop.offset root)).set 23 Setup.ppnMask
  ⟨r,put (physical (sp d + 40)) 8 indexMask t.mem⟩

theorem handleRun (h : Request s root d source rank lo hi) :
    Early.run handlePC (accepted s d source rank lo hi) handle imageBank =
      some (rootPC,opened s d source rank lo hi) := by
  have slot := h.layout.slot 8
  have space := (testingEdits h.toCheckArgs).has (h.space slot.1.2)
  apply Instruction.link (ops := rv_ops% handle) (by kernel_rfl)
  erw [move rank (by exact h.order),
    Segment.store (op := .sd) (va := sp d + 8) slot.1.1 space (Stack.addr d + 208)
      (by rfl) (by exact h.result),literal 0]
  rfl

theorem rootWord (h : Request s root d source rank lo hi) :
    Read imageBank (opened s d source rank lo hi).mem (Stack.addr d) 8 (Slot.va root 0) := by
  have endAt := h.layout.base
  have start := h.layout.room.base
  have slot := h.layout.slot 8
  have base : (physical (sp d + 8)).toNat = initStackPA.toNat + (d-240 + 8) := slot.2
  have cut := h.layout.depth
  have word := (testingEdits h.toCheckArgs).keep h.frame (.inl (by rw [endAt,start.2]))
  exact ⟨start.1.1,(Writes.store (testing s d source rank).mem (physical (sp d + 8)) 8 (Stack.addr d + 208)).keep word (.inl (by rw [start.2]; omega))⟩

theorem rootRun (h : Request s root d source rank lo hi) :
    Early.run rootPC (opened s d source rank lo hi) rootOps imageBank =
      some (savePC,prepared s root d source rank lo hi) := by
  have baseWord : (-1 : PAddr) <<< 45 = Setup.metaBase := by decide +kernel
  have base : (-1 : PAddr) <<< 47 = direct 0 := by decide +kernel
  apply Instruction.link (ops := rv_ops% rootOps) (by kernel_rfl)
  erw [Segment.deref (rootWord h) (by exact h.table),literal (-1),
    core 12 (-4096),core 13 upperMask,literal 1,
    Segment.shl Setup.metaBase (by exact baseWord),Segment.shl (direct 0) (by exact base),
    Segment.shr indexMask]
  rfl

theorem openSpace (h : Request s root d source rank lo hi) : Walk.StackSpace (opened s d source rank lo hi).mem :=
  fun hit => (Writes.store (accepted s d source rank lo hi).mem (physical (sp d + 8)) 8
    (Stack.addr d + 208)).has ((testingEdits h.toCheckArgs).has (h.space hit))

theorem cacheRun (h : Request s root d source rank lo hi) :
    Early.run savePC (prepared s root d source rank lo hi) save imageBank =
      some (biasPC,cached s root d source rank lo hi) := by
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
