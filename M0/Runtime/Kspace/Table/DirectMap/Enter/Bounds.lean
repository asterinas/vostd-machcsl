import M0.Runtime.Kspace.Table.DirectMap.Enter.Spec
import M0.Runtime.Kspace.Pool.Transfer.Caller.Large
import M0.Runtime.Metadata.Borrow.Segment.Arithmetic
import M0.Runtime.Metadata.Steps

/-! The request is present and no larger than the original guard.
The level at offset 105 is used here, before inspecting the live level. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Enter
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Pool.Transfer
open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

variable {exec : Bool}
variable {s t u : State} {d : Nat} {a limit pa : PAddr} {l : Depth} {page live : Page} {guard : Depth} {m n : Memory}

open PadIntegral (move literal core branch)

def openedCursor (s : State) (d : Nat) (va last : PAddr) : State :=
  let t := ((s.set 8 (Stack.addr d + 48)).set 10 va).set 12 last
  (t.set 9 (Stack.addr d + 208)).set 11 1

def checkedCursor (s : State) (page : Page) (l : Page) : State :=
  (((s.set 11 page.tag).set 21 page.tag).set 11 4).set 11 l.tag

abbrev opened (s : State) (d : Nat) (limit pa : PAddr) :=
  openedCursor s d (direct pa) (direct limit)

abbrev checkedAt (s : State) (page : Page) (l : Depth) :=
  checkedCursor s page (.large l)

def scaledAt (s : State) (page : Page) : State :=
  let t := ((s.set 20 (page.tag <<< 3)).set 20 page.factor).set 11 page.arg
  ((t.set 13 page.count).set 14 51).set 13 4096

abbrev checked (s : State) (l : Depth) := checkedAt s (.large l) l
abbrev scaled (s : State) (l : Depth) := scaledAt s (.large l)

theorem firstByte (limit : PAddr) :
    Load.lbu.extend (Cursor.Lock.byteLevel limit) = (first limit).tag := by
  rw [firstTag,Cursor.Lock.byteLevel,Cursor.level]
  split <;> rfl

section
variable {va last : PAddr} {guardLevel : Page}

theorem boundsCursor (forward : va.ult last = true)
    (obj : CursorFields s.mem d va last live guardLevel)
    (request : RequestFor s.mem d page pa exec)
    (cursor : s.regs.get 10 = Stack.addr d + 48)
    (arg : s.regs.get 11 = Stack.addr d + 208) :
    Early.run rangePC s bounds imageBank = some (levelPC,openedCursor s d va last) := by
  have start : s.regs.get 10 + 80 = Stack.addr d + 48 + 80 := by rw [cursor]
  have ptr : s.regs.get 11 + 0#64 = Stack.addr d + 208 := by rw [arg,BitVec.add_zero]
  have ok : bcond .BGEU va last = false := by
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

theorem levelCursor (obj : CursorFields s.mem d va last live guardLevel)
    (request : RequestFor s.mem d page pa exec) (ordered : page.tag ≤ guardLevel.tag)
    (cursor : s.regs.get 8 = Stack.addr d + 48)
    (arg : s.regs.get 9 = Stack.addr d + 208) :
    Early.run levelPC s level imageBank = some (factorPC,checkedCursor s page guardLevel) := by
  have addr : s.regs.get 9 + 1 = Stack.addr d + 209 := by rw [arg,BitVec.add_assoc]; rfl
  have mask : Load.lbu.extend page.level &&& 255 = page.tag := by
    cases page with
    | base => decide +kernel
    | large k => cases k <;> decide +kernel
  have bound : bcond .BLTU 4 page.tag = false := by
    cases page with
    | base => decide +kernel
    | large k => cases k <;> decide +kernel
  have same : bcond .BLTU (Load.lbu.extend guardLevel.level) page.tag = false := by
    change guardLevel.tag.ult page.tag = false
    exact Bool.eq_false_iff.mpr fun bad =>
      Nat.not_lt_of_le (BitVec.le_def.mp ordered) (BitVec.ult_iff_toNat_lt.mp bad)
  apply Instruction.link (ops := rv_ops% level) (by kernel_rfl)
  erw [PadIntegral.load (op := .lbu) request.level (by exact addr),
    Caller.andi page.tag (by exact mask),literal 4,
    branch (dest := invalidPC) false (by decide +kernel) (by exact bound) (by kernel_rfl),
    PadIntegral.load (op := .lbu) obj.current (by exact congrArg (· + 105) cursor),
    branch (dest := invalidPC) false (by decide +kernel) (by exact same) (by kernel_rfl)]
  rfl

end

theorem boundsRunFor (forward : (direct pa).ult (direct limit) = true)
    (obj : Fields s.mem d limit pa live guard)
    (request : Request s.mem d limit pa page)
    (cursor : s.regs.get 10 = Stack.addr d + 48)
    (arg : s.regs.get 11 = Stack.addr d + 208) :
    Early.run rangePC s bounds imageBank = some (levelPC,opened s d limit pa) :=
  boundsCursor forward obj.general request cursor arg

theorem boundsRun (forward : (direct pa).ult (direct limit) = true)
    (obj : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) (direct pa))
    (request : Request s.mem d limit pa page)
    (cursor : s.regs.get 10 = Stack.addr d + 48)
    (arg : s.regs.get 11 = Stack.addr d + 208) :
    Early.run rangePC s bounds imageBank = some (levelPC,opened s d limit pa) :=
  boundsRunFor forward (.ofObject obj) request cursor arg

theorem levelRunFor (obj : Fields s.mem d limit pa live guard)
    (request : Request s.mem d limit pa page) (ordered : page.tag ≤ guard.tag)
    (cursor : s.regs.get 8 = Stack.addr d + 48)
    (arg : s.regs.get 9 = Stack.addr d + 208) :
    Early.run levelPC s level imageBank = some (factorPC,checkedAt s page guard) :=
  levelCursor obj.general request ordered cursor arg

theorem levelRunAt (obj : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) (direct pa))
    (request : Request s.mem d limit pa page) (ordered : page.tag ≤ (first limit).tag)
    (cursor : s.regs.get 8 = Stack.addr d + 48)
    (arg : s.regs.get 9 = Stack.addr d + 208) :
    Early.run levelPC s level imageBank = some (factorPC,checkedAt s page (first limit)) :=
  levelRunFor (.ofObject obj) request ordered cursor arg

theorem levelRun (obj : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) (direct pa))
    (request : Request s.mem d limit pa)
    (cursor : s.regs.get 8 = Stack.addr d + 48)
    (arg : s.regs.get 9 = Stack.addr d + 208) :
    Early.run levelPC s level imageBank = some (factorPC,checked s (first limit)) :=
  levelRunAt obj request (BitVec.le_refl _) cursor arg

theorem factorRunAt (tag : s.regs.get 21 = page.tag) :
    Early.run factorPC s factor imageBank = some (shiftPC,scaledAt s page) := by
  have mul : s.regs.get 21 <<< 3 = page.tag <<< 3 := by rw [tag]
  have sum : (page.tag <<< 3) + s.regs.get 21 = page.factor := by rw [tag]; rfl
  have ok : bcond .BLTU 51 page.count = false := by
    cases page with
    | base => decide +kernel
    | large k => cases k <;> decide +kernel
  apply Instruction.link (ops := rv_ops% factor) (by kernel_rfl)
  erw [Segment.shl (page.tag <<< 3) (by exact mul),Segment.add page.factor (by exact sum),
    Steps.addi page.arg,Caller.andi page.count (by rfl),literal 51,
    branch (dest := largePC) false (by decide +kernel) (by exact ok) (by kernel_rfl),
    core 13 4096]
  rfl

theorem factorRun (tag : s.regs.get 21 = l.tag) :
    Early.run factorPC s factor imageBank = some (shiftPC,scaled s l) :=
  factorRunAt (page := .large l) tag

end M0.Runtime.Kspace.Table.DirectMap.Enter
