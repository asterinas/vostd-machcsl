import M0.Runtime.Kspace.Table.DirectMap.Enter.Spec
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic
import M0.Runtime.Metadata.Steps

/-! The request is present. Its level agrees with the current cursor,
so neither the out-of-range branch nor the oversized shift is taken. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {s t u : State} {d : Nat} {a limit pa : PAddr} {l : Depth} {m n : Memory}

open PadIntegral (move literal core branch)

def opened (s : State) (d : Nat) (limit pa : PAddr) : State :=
  let t := ((s.set 8 (Stack.addr d + 48)).set 10 (direct pa)).set 12 (direct limit)
  (t.set 9 (Stack.addr d + 208)).set 11 1

def checked (s : State) (l : Depth) : State :=
  (((s.set 11 l.tag).set 21 l.tag).set 11 4).set 11 l.tag

def scaled (s : State) (l : Depth) : State :=
  let t := ((s.set 20 (l.tag <<< 3)).set 20 l.factor).set 11 l.arg
  ((t.set 13 l.count).set 14 51).set 13 4096

theorem firstTag (limit : PAddr) : (first limit).tag = Cursor.level limit := by
  unfold first Cursor.level
  split <;> rfl

theorem firstByte (limit : PAddr) :
    Load.lbu.extend (Cursor.Lock.byteLevel limit) = (first limit).tag := by
  rw [firstTag,Cursor.Lock.byteLevel,Cursor.level]
  split <;> rfl

theorem boundsRun (forward : (direct pa).ult (direct limit) = true)
    (obj : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) (direct pa))
    (request : Request s.mem d limit pa)
    (cursor : s.regs.get 10 = Stack.addr d + 48)
    (arg : s.regs.get 11 = Stack.addr d + 208) :
    Early.run rangePC s bounds imageBank = some (levelPC,opened s d limit pa) := by
  have start : s.regs.get 10 + 80 = Stack.addr d + 48 + 80 := by rw [cursor]
  have ptr : s.regs.get 11 + 0#64 = Stack.addr d + 208 := by rw [arg,BitVec.add_zero]
  have ok : bcond .BGEU (direct pa) (direct limit) = false := by
    simp only [bcond,forward,Bool.not_true]
  apply Instruction.link (ops := rv_ops% bounds) (by kernel_rfl)
  erw [move (Stack.addr d + 48) (by exact cursor),
    PadIntegral.load (op := .ld) obj.start (by exact start),
    PadIntegral.load (op := .ld) obj.stop,
    branch (dest := emptyPC) false (by decide +kernel) (by exact ok) (by kernel_rfl),
    move (Stack.addr d + 208) (by exact arg),
    PadIntegral.load (op := .lbu) request.present (by exact ptr),
    branch (dest := levelPC) true (by decide +kernel) (by kernel_rfl) (by kernel_rfl)]
  rfl

theorem levelRun (obj : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) (direct pa))
    (request : Request s.mem d limit pa)
    (cursor : s.regs.get 8 = Stack.addr d + 48)
    (arg : s.regs.get 9 = Stack.addr d + 208) :
    Early.run levelPC s level imageBank = some (factorPC,checked s (first limit)) := by
  let l := first limit
  have addr : s.regs.get 9 + 1 = Stack.addr d + 209 := by rw [arg,BitVec.add_assoc]; rfl
  have mask : Load.lbu.extend l.level &&& 255 = l.tag := by
    generalize l = k
    cases k <;> decide +kernel
  have bound : bcond .BLTU 4 l.tag = false := by
    generalize l = k
    cases k <;> decide +kernel
  have same : bcond .BLTU (Load.lbu.extend (Cursor.Lock.byteLevel limit)) l.tag = false := by
    rw [firstByte]
    change bcond .BLTU l.tag l.tag = false
    generalize l = k
    cases k <;> decide +kernel
  apply Instruction.link (ops := rv_ops% level) (by kernel_rfl)
  erw [PadIntegral.load (op := .lbu) request.level (by exact addr),
    Caller.andi l.tag (by exact mask),literal 4,
    branch (dest := invalidPC) false (by decide +kernel) (by exact bound) (by kernel_rfl),
    PadIntegral.load (op := .lbu) obj.current (by exact congrArg (· + 105) cursor),
    branch (dest := invalidPC) false (by decide +kernel) (by exact same) (by kernel_rfl)]
  rw [firstByte]
  rfl

theorem factorRun (tag : s.regs.get 21 = l.tag) :
    Early.run factorPC s factor imageBank = some (shiftPC,scaled s l) := by
  have mul : s.regs.get 21 <<< 3 = l.tag <<< 3 := by rw [tag]
  have sum : (l.tag <<< 3) + s.regs.get 21 = l.factor := by rw [tag]; rfl
  have ok : bcond .BLTU 51 l.count = false := by cases l <;> decide +kernel
  apply Instruction.link (ops := rv_ops% factor) (by kernel_rfl)
  erw [Segment.shl (l.tag <<< 3) (by exact mul),Segment.add l.factor (by exact sum),
    Steps.addi l.arg,Caller.andi l.count (by rfl),literal 51,
    branch (dest := largePC) false (by decide +kernel) (by exact ok) (by kernel_rfl),
    core 13 4096]
  rfl

end M0.Runtime.Kspace.Table.DirectMap.Enter
