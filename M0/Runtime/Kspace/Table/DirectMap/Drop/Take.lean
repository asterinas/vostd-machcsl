import M0.Runtime.Kspace.Table.DirectMap.Drop.Push

/-! Move the only active guard out of the cursor. The descriptor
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
open private byte from M0.Runtime.Kspace.Pool.Transfer.Global.Layout

def loaded (s : State) (d : Nat) (a limit : PAddr) : State :=
  let t := (s.set 12 (slotIndex limit <<< 4)).set 12 (tagAddr d limit)
  ⟨((t.regs.set 13 1).set 14 (Slot.va a 0)),taken s.mem d limit⟩

def sized (s : State) (limit : PAddr) :=
  let t := (s.set 11 (Cursor.Lock.count limit)).set 12 (Cursor.Lock.count limit <<< 3)
  let t := (t.set 11 (Cursor.Lock.timesNine limit)).set 11 (Cursor.Lock.timesNine limit + 55)
  (t.set 11 (Cursor.Lock.amount limit)).set 12 52

def boundsLoaded (s : State) (limit : PAddr) :=
  ((s.set 12 (direct 0)).set 15 (-4096)).set 13 (direct limit)

def afterState (s : State) (d : Nat) (a limit : PAddr) :=
  let t := s.set 13 4
  boundsLoaded (sized (loaded t d a limit) limit) limit

def prepared (s : State) (d : Nat) (a limit : PAddr) := afterState (cleared s d limit) d a limit

theorem checkRun (level : s.regs.get 12 = slotIndex limit) :
    Early.run checkPC s check imageBank = some (takePC,s.set 13 4) := by
  have ok : bcond .BEQ (s.regs.get 12) 4 = false := by
    rw [level]
    exact (degree limit).2.2.2.2.1
  apply Instruction.link (ops := rv_ops% check) (by kernel_rfl)
  erw [literal 4,branch (dest := invalidPC) false (by decide +kernel) (by exact ok) (by kernel_rfl)]
  rfl

variable {va : PAddr}

theorem takeRun (cursor : s.regs.get 10 = base d) (level : s.regs.get 12 = slotIndex limit)
    (obj : Cursor.New.Return.Object s.mem a limit d (base d) va) :
    Early.run takePC s take imageBank = some (sizePC,loaded s d a limit) := by
  have old := activeTag obj
  have addr : (slotIndex limit <<< 4) + s.regs.get 10 = tagAddr d limit := by
    rw [cursor,BitVec.add_comm,(degree limit).2.2.2.2.2]
    rfl
  have guard : tagAddr d limit + 8 =
      base d + BitVec.ofNat 64 (16 * Pack.selected limit + 8) := by
    rw [tagAddr,tag,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  apply Instruction.link (ops := rv_ops% take) (by kernel_rfl)
  erw [Segment.shl (slotIndex limit <<< 4) (by exact congrArg (fun v : PAddr => v <<< (4 : Nat)) level),
    Segment.add (tagAddr d limit) (by exact addr),
    Segment.deref (va := tagAddr d limit) (x := 1) old,
    PadIntegral.load (op := .ld) (x := Slot.va a 0) obj.guard (by exact guard),
    Segment.store (op := .sd) (va := tagAddr d limit) old.1 ⟨_,old.2⟩ 0
      (by exact BitVec.add_zero _),
    branch (dest := absentPC) false (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
  rfl

theorem sizeRun (level : s.regs.get 11 = Cursor.level limit) :
    Early.run sizePC s sizeSites imageBank = some (rangePC,sized s limit) := by
  apply Instruction.link (ops := rv_ops% sizeSites) (by kernel_rfl)
  erw [Steps.addi (Cursor.Lock.count limit) (by exact congrArg (· + 1) level),
    Segment.shl (Cursor.Lock.count limit <<< 3),Segment.add (Cursor.Lock.timesNine limit),
    Steps.addi (Cursor.Lock.timesNine limit + 55),Pool.Transfer.Caller.andi (Cursor.Lock.amount limit)
      (by rfl),literal 52,branch (dest := past) false (by decide +kernel)
      (by exact (Cursor.Lock.legalShift limit).1) (by kernel_rfl)]
  rfl

theorem rangeRun (cursor : s.regs.get 10 = base d) (room : Cursor.Room d)
    (obj : Cursor.New.Return.Object m a limit d (base d) va) (mem : s.mem = taken m d limit) :
    Early.run rangePC s load imageBank = some (shiftPC,boundsLoaded s limit) := by
  have keep (n : Nat) {value : PAddr} (low : 88 ≤ n) (high : n ≤ 96)
      (word : Read imageBank m (base d + BitVec.ofNat 64 n) 8 value) :
      Read imageBank s.mem (base d + BitVec.ofNat 64 n) 8 value := by
    rw [mem]
    refine ⟨word.1,(tagWrites m d limit).keep word.2 (.inl ?_)⟩
    have hi := (selectedBound limit).2
    have sum : base d + BitVec.ofNat 64 n = Stack.addr d + BitVec.ofNat 64 (48+n) := by
      rw [base,BitVec.ofNat_add,BitVec.add_assoc]; rfl
    rw [tagAddr,tagPosition room hi,sum]
    have pos := (byte (d + (48+n)) (by have := room.upper; omega)).2.2
    rw [Stack.plus,pos]
    omega
  apply Instruction.link (ops := rv_ops% load) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) (x := direct 0) (keep 88 (by decide) (by decide) obj.position)
      (by exact congrArg (· + 88) cursor),PadIntegral.core 15 (-4096),
    PadIntegral.load (op := .ld) (x := direct limit) (keep 96 (by decide) (by decide) obj.stop)
      (by exact congrArg (· + 96) cursor)]
  rfl

theorem takeAt (obj : Cursor.New.Return.Object s.mem a limit d (base d) va)
    (room : Cursor.Room d) (cursor : s.regs.get 10 = base d)
    (level : s.regs.get 11 = Cursor.level limit) (index : s.regs.get 12 = slotIndex limit) :
    Early.run checkPC s after imageBank = some (shiftPC,afterState s d a limit) := by
  let t := s.set 13 4
  have checkPath := checkRun index
  have loadPath := takeRun (s := t) (d := d) (a := a) (va := va) (limit := limit) cursor index obj
  have scalePath := sizeRun (s := loaded t d a limit) (limit := limit) level
  have last := rangeRun (s := sized (loaded t d a limit) limit) (m := s.mem)
    (d := d) (a := a) (va := va) (limit := limit) cursor room obj rfl
  exact Early.run_chain (Early.run_chain checkPath loadPath) (Early.run_chain scalePath last)

theorem takeGuard (h : Ready s d a limit) (cursor : s.regs.get 10 = base d) :
    Early.run checkPC (cleared s d limit) after imageBank =
      some (shiftPC,prepared s d a limit) := by
  obtain ⟨va,obj⟩ := h.object
  have keep := afterSpill h.room h.depth obj
  exact takeAt (s := cleared s d limit) (d := d) (a := a) (va := va) (limit := limit)
    keep h.room cursor rfl rfl

end M0.Runtime.Kspace.Table.DirectMap.Drop
