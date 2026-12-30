import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropClear

/-! Transfer the original parent guard to the release routine.
The loop has erased both lower tags but leaves the lock range,
parent descriptor and caller's return slot available. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open LeanRV64D MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

namespace Destructor
open DirectMap.Drop
open PadIntegral (Read)
open Report (Word)

variable {m n : Memory} {root limit : PAddr} {i : Nat}

def readyToShift (s : State) (root limit : PAddr) :=
  afterState (atTake s limit) d root limit

def afterShift (s : State) (root limit : PAddr) :=
  (readyToShift s root limit).set 11 (Cursor.Lock.alignedMask limit)

def exitState (s : State) (root limit : PAddr) :=
  let t := ((afterShift s root limit).set 11 (Cursor.Lock.subtreeBase limit)).set 10 (Slot.va root 0)
  ((t.set 1 (s.regs.get 1)).set 2 (Stack.addr d)).set 6 (PcRel.upper Drop.tailPC Drop.exitPC)

theorem loadParent (cursor : s.regs.get 10 = base d) (level : s.regs.get 12 = slotIndex limit)
    (h : Upper s.mem root limit) :
    Early.run takePC s Drop.take imageBank = some (sizePC,loaded s d root limit) := by
  have active : Read imageBank s.mem (tagAddr d limit) 8 1 := by
    rw [tagAddr,h.selected]
    exact h.active
  have addr : (slotIndex limit <<< 4) + s.regs.get 10 = tagAddr d limit := by
    rw [cursor,BitVec.add_comm,(degree limit).2.2.2.2.2]
    rfl
  have guard : tagAddr d limit + 8 = tag d 2 + 8 := by rw [tagAddr,h.selected]
  apply Instruction.link (ops := rv_ops% Drop.take) (by kernel_rfl)
  erw [Segment.shl (slotIndex limit <<< 4) (by exact congrArg (fun v : PAddr => v <<< (4 : Nat)) level),
    Segment.add (tagAddr d limit) (by exact addr),
    Segment.deref (va := tagAddr d limit) (x := 1) active,
    PadIntegral.load (op := .ld) (x := Slot.va root 0) h.descriptor (by exact guard),
    Segment.store (op := .sd) (va := tagAddr d limit) active.1 ⟨_,active.2⟩ 0
      (by exact BitVec.add_zero _),
    PadIntegral.branch (dest := absentPC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
  rfl

theorem loadRange (cursor : s.regs.get 10 = base d) (h : Upper m root limit)
    (mem : s.mem = taken m d limit) :
    Early.run rangePC s Drop.load imageBank = some (Drop.shiftPC,boundsLoaded s limit) := by
  have edit := tagWrites m d limit
  rw [tagAddr,h.selected,← mem] at edit
  have low : Read imageBank s.mem (base d + 88) 8 (direct 0) :=
    ⟨h.beginAt.1,edit.keep h.beginAt.2 (by decide +kernel)⟩
  have high : Read imageBank s.mem (base d + 96) 8 (direct limit) :=
    ⟨h.stop.1,edit.keep h.stop.2 (by decide +kernel)⟩
  apply Instruction.link (ops := rv_ops% Drop.load) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) (x := direct 0) low (by exact congrArg (· + 88) cursor),
    PadIntegral.core 15 (-4096),PadIntegral.load (op := .ld) (x := direct limit) high
      (by exact congrArg (· + 96) cursor)]
  rfl

theorem takeOriginal (h : Ready s root limit) (cursor : s.regs.get 10 = base d) :
    Early.run Drop.checkPC (atTake s limit) Drop.after imageBank =
      some (Drop.shiftPC,readyToShift s root limit) := by
  let t := (atTake s limit).set 13 4
  have checkPath := checkRun (s := atTake s limit) (limit := limit) rfl
  have loadPath := loadParent (s := t) (root := root) (limit := limit) cursor rfl h.afterClear
  have scalePath := sizeRun (s := loaded t d root limit) (limit := limit) rfl
  have last := loadRange (s := Drop.sized (loaded t d root limit) limit) cursor h.afterClear rfl
  exact Early.run_chain (Early.run_chain checkPath loadPath) (Early.run_chain scalePath last)

theorem restoreCaller (h : Ready s root limit) :
    Early.run restorePC (afterShift s root limit) Drop.restore imageBank =
      some (Drop.exitPC,exitState s root limit) := by
  have savedAt : Stack.addr d + (-16) + 8 = Drop.saved d := by rw [Drop.saved,BitVec.add_assoc]; rfl
  have back : Stack.addr d + (-16) + 16 = Stack.addr d := by decide +kernel
  apply Instruction.link (ops := rv_ops% Drop.restore) (by kernel_rfl)
  erw [Segment.mask (Cursor.Lock.subtreeBase limit) (by exact (Cursor.Lock.legalShift limit).2),
    PadIntegral.move (Slot.va root 0),PadIntegral.load (op := .ld) (x := s.regs.get 1)
      (savedAgain h) (by exact savedAt),PadIntegral.adjust (Stack.addr d) (by exact back),
    PadIntegral.core 6 (PcRel.upper Drop.tailPC Drop.exitPC)]
  kernel_rfl

theorem post (h : Ready s root limit) :
    Post s (exitState (Drop.called s d) root limit) root limit := by
  have enter : Ready (Drop.called s d) root limit := ⟨⟨h.stack,h.space⟩,h.view⟩
  obtain ⟨edits,rootSlot⟩ := stackWrites enter
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,clearedTags enter,fun ok => edits.has (h.space ok)⟩,
    ?_,edits,rootSlot⟩
  intro k other
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at other
  obtain ⟨a,b,c,e,f,g,h,i,j⟩ := other
  simp only [exitState,afterShift,readyToShift,afterState,boundsLoaded,Drop.sized,loaded,atTake,
    clearAt,initial,Drop.start,bounded,spilled,Drop.called,State.set,RegMap.get,RegMap.set,
    ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right e,ite_eq_right f,
    ite_eq_right g,ite_eq_right h,ite_eq_right i,ite_eq_right j]

end Destructor
end M0.Runtime.Kspace.Table.Boot.Linear.Fill
