import M0.Runtime.Kspace.Table.DirectMap.Down.Spec
import M0.Runtime.Kspace.Table.DirectMap.Enter.Bounds
import M0.Runtime.Kspace.Table.AllocEntry.Install.Prepare

/-! Follow the backward jump into the active guard, then derive the
load address from the guarded descriptor and the cursor's VPN. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Down
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Cursor.New.Pack (selected)
open Cursor.Dfs.Start (ppnMask)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

open PadIntegral (literal branch core)
open Pool.Transfer.Caller (andi)
variable {s : State} {a limit va : PAddr} {i d : Nat}

def initial (s : State) (d : Nat) :=
  let t := (s.set 18 (Stack.addr d + 327)).set 19 Cursor.location
  let t := ((t.set 23 3).set 24 1).set 10 (BitVec.ofInt 64 (-1048576))
  ((t.set 26 (-1)).set 25 ppnMask).set 26 Borrow.Setup.metaBase

def compared (s : State) (limit : PAddr) := s.set 12 (Cursor.level limit)

def chosen (s : State) (limit : PAddr) (d : Nat) :=
  let t := (s.set 10 (Cursor.level limit + (-1))).set 10 (Check.offset limit)
  t.set 13 (Check.guardVA limit d)

def fetched (s : State) (a va : PAddr) :=
  ((s.set 10 1).set 14 va).set 10 (Slot.va a 0)

def scaled (s : State) (limit : PAddr) :=
  let t := (s.set 15 ((first limit).tag <<< 3)).set 12 (first limit).factor
  t.set 12 (Check.amount limit)

def shifted (s : State) (limit va : PAddr) :=
  (scaled s limit).set 12 (Check.shiftedAt limit va)

def located (s : State) (a : PAddr) (i : Nat) :=
  let t := (s.set 14 (Slot.va a 0 >>> 6)).set 15 (Table.Enter.ord i)
  let t := (t.set 14 ((Slot.va a 0 >>> 6) <<< 12)).set 14 (direct a)
  (t.set 12 (Table.Enter.offset i)).set 12 (wordAt (direct a) i)

theorem initRun (h : Ready s a d limit va i) :
    Early.run entry s init imageBank = some (comparePC,initial s d) := by
  apply Instruction.link (ops := rv_ops% init) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) h.object.token (by exact congrArg (· + 64) h.cursor),
    PadIntegral.load (op := .ld) h.object.location (by exact congrArg (· + 72) h.cursor),
    literal 3,literal 1,core 10 (BitVec.ofInt 64 (-1048576)),literal (-1),
    Segment.shr ppnMask,Segment.shl Borrow.Setup.metaBase
      (by exact (show (-1 : PAddr) <<< 45 = Borrow.Setup.metaBase by decide +kernel)),
    Steps.jump comparePC]
  rfl

theorem compareRun (current : s.regs.get 11 = Cursor.level limit)
    (order : s.regs.get 21 ≤ Cursor.level limit) :
    Early.run comparePC s compareLevel imageBank = some (selectPC,compared s limit) := by
  have mask : s.regs.get 11 &&& 255 = Cursor.level limit := by
    rw [current,Cursor.level]; split <;> rfl
  have valid : bcond .BLTU (Cursor.level limit) (s.regs.get 21) = false :=
    Bool.eq_false_iff.mpr fun bad =>
      Nat.not_lt_of_le (BitVec.le_def.mp order) (BitVec.ult_iff_toNat_lt.mp bad)
  apply Instruction.link (ops := rv_ops% compareLevel) (by kernel_rfl)
  erw [andi (Cursor.level limit) (by exact mask),
    branch (dest := rv_pc% KA.cursorMap [181]) false (by decide +kernel)
      (by exact valid) (by kernel_rfl),Steps.jump selectPC]
  rfl

theorem selectRun (current : s.regs.get 12 = Cursor.level limit)
    (maximum : s.regs.get 23 = 3) (cursor : s.regs.get 8 = Stack.addr d + 48) :
    Early.run selectPC s select imageBank = some (guardPC,chosen s limit d) := by
  have range : bcond .BLTU (s.regs.get 23) (Cursor.level limit + (-1)) = false := by
    rw [maximum,Cursor.level]; split <;> decide +kernel
  have offset : (Cursor.level limit + (-1)) <<< 4 = Check.offset limit := by
    unfold Cursor.level Check.offset selected
    split <;> decide +kernel
  have add : s.regs.get 8 + Check.offset limit = Check.guardVA limit d := by
    rw [cursor]; rfl
  apply Instruction.link (ops := rv_ops% select) (by kernel_rfl)
  erw [Steps.addi (Cursor.level limit + (-1)) (by exact congrArg (· + (-1)) current),
    branch (dest := rv_pc% KA.cursorMap [290]) false (by decide +kernel)
      (by exact range) (by kernel_rfl),
    Segment.shl (Check.offset limit) (by exact offset),Segment.add (Check.guardVA limit d) (by exact add)]
  rfl

theorem guardRun (cursor : s.regs.get 8 = Stack.addr d + 48)
    (ptr : s.regs.get 13 = Check.guardVA limit d)
    (obj : Cursor.New.Return.Object s.mem a limit d (Stack.addr d + 48) va) :
    Early.run guardPC s readGuard imageBank = some (scalePC,fetched s a va) := by
  have below : selected limit < 4 := by unfold selected; split <;> decide
  have live := obj.tag _ below
  rw [Cursor.New.Pack.active,ite_eq_left rfl] at live
  have off : s.regs.get 13 + 8 =
      Stack.addr d + 48 + BitVec.ofNat 64 (16 * selected limit + 8) := by
    rw [ptr,Check.guardVA,Check.offset,BitVec.add_assoc,BitVec.ofNat_add]; rfl
  apply Instruction.link (ops := rv_ops% readGuard) (by kernel_rfl)
  erw [Segment.deref live (by exact ptr),branch (dest := rv_pc% KA.cursorMap [221]) false
      (by decide +kernel) (by rfl) (by kernel_rfl),
    PadIntegral.load (op := .ld) obj.start (by exact congrArg (· + 80) cursor),
    PadIntegral.load (op := .ld) obj.guard (by exact off)]
  rfl

theorem scaleRun (current : s.regs.get 12 = Cursor.level limit) :
    Early.run scalePC s scale imageBank = some (shiftPC,scaled s limit) := by
  rw [← Enter.firstTag] at current
  have sum : s.regs.get 12 + ((first limit).tag <<< 3) = (first limit).factor := by
    rw [current,BitVec.add_comm]; rfl
  apply Instruction.link (ops := rv_ops% scale) (by kernel_rfl)
  erw [Segment.shl ((first limit).tag <<< 3) (by exact congrArg (fun x : PAddr => x <<< 3) current),
    Segment.add (first limit).factor (by exact sum),Steps.addi (Check.amount limit)]
  rfl

theorem shiftRun (current : s.regs.get 12 = Cursor.level limit) (start : s.regs.get 14 = va) :
    Early.run scalePC s (scale ++ shift) imageBank = some (indexPC,shifted s limit va) := by
  refine Early.run_chain (scaleRun current) ?_
  apply Instruction.link (ops := rv_ops% shift) (by kernel_rfl)
  erw [Steps.alu (Check.shiftedAt limit va) (by
    change s.regs.get 14 >>> Sail.BitVec.extractLsb (Check.amount limit) 5 0 = _
    rw [start]; rfl)]
  rfl

theorem locateRun (desc : s.regs.get 10 = Slot.va a 0)
    (index : s.regs.get 12 &&& 511 = Table.Enter.ord i)
    (bias : s.regs.get 22 = Clear.delta) (aligned : a.toNat % 4096 = 0) :
    Early.run indexPC s locate imageBank = some (exitPC,located s a i) := by
  have page : ((Slot.va a 0 >>> 6) <<< 12) + s.regs.get 22 = direct a := by
    rw [bias,Clear.address aligned]
  have addr : Table.Enter.offset i + direct a = wordAt (direct a) i := by
    rw [BitVec.add_comm]; rfl
  apply Instruction.link (ops := rv_ops% locate) (by kernel_rfl)
  erw [Segment.shr (Slot.va a 0 >>> 6) (by exact congrArg (fun x : PAddr => x >>> 6) desc),
    andi (Table.Enter.ord i) (by exact index),Segment.shl ((Slot.va a 0 >>> 6) <<< 12),
    Segment.add (direct a) (by exact page),
    Segment.shl (Table.Enter.offset i) (by exact AllocEntry.Install.shift _),
    Segment.add (wordAt (direct a) i) (by exact addr)]
  rfl

def arguments (s : State) (a limit va : PAddr) (d : Nat) :=
  fetched (chosen (compared (initial s d) limit) limit d) a va

def result (s : State) (a limit va : PAddr) (d i : Nat) :=
  located (shifted (arguments s a limit va d) limit va) a i

theorem execute (h : Ready s a d limit va i) :
    Early.run entry s sites imageBank = some (exitPC,result s a limit va d i) := by
  have cmp := compareRun (s := initial s d) (limit := limit) h.current h.request
  have pick := selectRun (s := compared (initial s d) limit) (limit := limit) (d := d) rfl rfl h.cursor
  have get := guardRun (s := chosen (compared (initial s d) limit) limit d)
    (limit := limit) (d := d) (a := a) (va := va) h.cursor rfl h.object
  have scalePath := shiftRun (s := arguments s a limit va d) (limit := limit) (va := va) rfl rfl
  have pos := locateRun (s := shifted (arguments s a limit va d) limit va) (a := a) (i := i)
    rfl h.index h.bias h.aligned
  exact Early.run_chain (Early.run_chain (Early.run_chain (initRun h) cmp)
    (Early.run_chain pick get)) (Early.run_chain scalePath pos)

theorem post (h : Ready s a d limit va i) :
    Post s (result s a limit va d i) a d limit i := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,h.bound,rfl,rfl,rfl,rfl,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e,f,g,h,i,j,l⟩ := hk
  simp only [result,located,shifted,scaled,arguments,fetched,chosen,compared,initial,
    State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d,
    ite_eq_right e,ite_eq_right f,ite_eq_right g,ite_eq_right h,ite_eq_right i,ite_eq_right j,ite_eq_right l]

end M0.Runtime.Kspace.Table.DirectMap.Down
