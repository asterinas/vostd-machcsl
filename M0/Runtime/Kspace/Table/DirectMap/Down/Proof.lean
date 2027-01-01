import M0.Runtime.Kspace.Table.DirectMap.Down.Spec
import M0.Runtime.Kspace.Table.DirectMap.Enter.Bounds
import M0.Runtime.Kspace.Table.AllocEntry.Install.Prepare

/-! Follow the backward jump into the active guard, then derive the
load address from the guarded descriptor and the cursor's VPN. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Down
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Cursor.Dfs.Start (Depth ppnMask)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

open PadIntegral (literal branch core)
open Pool.Transfer.Caller (andi)
variable {s : State} {a limit va : PAddr} {i d : Nat} {l : Depth}

def initialAt (s : State) (d : Nat) (source : PAddr) :=
  let t := (s.set 18 (Stack.addr d + 327)).set 19 source
  let t := ((t.set 23 3).set 24 1).set 10 (BitVec.ofInt 64 (-1048576))
  ((t.set 26 (-1)).set 25 ppnMask).set 26 Borrow.Setup.metaBase

abbrev initial (s : State) (d : Nat) := initialAt s d Cursor.location

def compared (s : State) (l : Depth) := s.set 12 l.tag

def chosen (s : State) (l : Depth) (d : Nat) :=
  let t := (s.set 10 (l.tag + (-1))).set 10 (Check.slotOffset (.large l))
  t.set 13 (Check.guardAt (.large l) d)

def fetched (s : State) (a va : PAddr) :=
  ((s.set 10 1).set 14 va).set 10 (Slot.va a 0)

def scaled (s : State) (l : Depth) :=
  let t := (s.set 15 (l.tag <<< 3)).set 12 l.factor
  t.set 12 (l.factor + 3)

def shifted (s : State) (l : Depth) (va : PAddr) :=
  (scaled s l).set 12 (Check.shiftedLevel (.large l) va)

def located (s : State) (a : PAddr) (i : Nat) :=
  let t := (s.set 14 (Slot.va a 0 >>> 6)).set 15 (Table.Enter.ord i)
  let t := (t.set 14 ((Slot.va a 0 >>> 6) <<< 12)).set 14 (direct a)
  (t.set 12 (Table.Enter.offset i)).set 12 (wordAt (direct a) i)

theorem initRunFor {source : PAddr} (cursor : s.regs.get 8 = Stack.addr d + 48)
    (token : PadIntegral.Read imageBank s.mem (Stack.addr d + 48 + 64) 8 (Stack.addr d + 327))
    (location : PadIntegral.Read imageBank s.mem (Stack.addr d + 48 + 72) 8 source) :
    Early.run entry s init imageBank = some (comparePC,initialAt s d source) := by
  apply Instruction.link (ops := rv_ops% init) (by kernel_rfl)
  erw [PadIntegral.load (op := .ld) token (by exact congrArg (· + 64) cursor),
    PadIntegral.load (op := .ld) location (by exact congrArg (· + 72) cursor),
    literal 3,literal 1,core 10 (BitVec.ofInt 64 (-1048576)),literal (-1),
    Segment.shr ppnMask,Segment.shl Borrow.Setup.metaBase
      (by exact (show (-1 : PAddr) <<< 45 = Borrow.Setup.metaBase by decide +kernel)),
    Steps.jump comparePC]
  rfl

theorem initRun (h : Ready s a d limit va i) :
    Early.run entry s init imageBank = some (comparePC,initial s d) :=
  initRunFor h.cursor h.object.token h.object.location

theorem compareRun (current : s.regs.get 11 = l.tag) (order : s.regs.get 21 ≤ l.tag) :
    Early.run comparePC s compareLevel imageBank = some (selectPC,compared s l) := by
  have mask : s.regs.get 11 &&& 255 = l.tag := by rw [current]; cases l <;> rfl
  have valid : bcond .BLTU l.tag (s.regs.get 21) = false :=
    Bool.eq_false_iff.mpr fun bad =>
      Nat.not_lt_of_le (BitVec.le_def.mp order) (BitVec.ult_iff_toNat_lt.mp bad)
  apply Instruction.link (ops := rv_ops% compareLevel) (by kernel_rfl)
  erw [andi l.tag (by exact mask),
    branch (dest := rv_pc% KA.cursorMap [181]) false (by decide +kernel)
      (by exact valid) (by kernel_rfl),Steps.jump selectPC]
  rfl

theorem selectRun (current : s.regs.get 12 = l.tag)
    (maximum : s.regs.get 23 = 3) (cursor : s.regs.get 8 = Stack.addr d + 48) :
    Early.run selectPC s select imageBank = some (guardPC,chosen s l d) := by
  have range : bcond .BLTU (s.regs.get 23) (l.tag + (-1)) = false := by
    rw [maximum]; cases l <;> decide +kernel
  have add : s.regs.get 8 + Check.slotOffset (.large l) = Check.guardAt (.large l) d := by
    rw [cursor]; rfl
  apply Instruction.link (ops := rv_ops% select) (by kernel_rfl)
  erw [Steps.addi (l.tag + (-1)) (by exact congrArg (· + (-1)) current),
    branch (dest := rv_pc% KA.cursorMap [290]) false (by decide +kernel)
      (by exact range) (by kernel_rfl),
    Segment.shl (Check.slotOffset (.large l)),Segment.add (Check.guardAt (.large l) d) (by exact add)]
  rfl

theorem guardRun (cursor : s.regs.get 8 = Stack.addr d + 48)
    (ptr : s.regs.get 13 = Check.guardAt (.large l) d)
    (guard : Check.Guard s.mem a d (.large l) va) :
    Early.run guardPC s readGuard imageBank = some (scalePC,fetched s a va) := by
  apply Instruction.link (ops := rv_ops% readGuard) (by kernel_rfl)
  erw [Segment.deref guard.active (by exact ptr),branch (dest := rv_pc% KA.cursorMap [221]) false
      (by decide +kernel) (by rfl) (by kernel_rfl),
    PadIntegral.load (op := .ld) guard.start (by exact congrArg (· + 80) cursor),
    PadIntegral.load (op := .ld) guard.descriptor (by exact congrArg (· + 8) ptr)]
  rfl

theorem scaleRun (current : s.regs.get 12 = l.tag) :
    Early.run scalePC s scale imageBank = some (shiftPC,scaled s l) := by
  have sum : s.regs.get 12 + (l.tag <<< 3) = l.factor := by
    rw [current,BitVec.add_comm]; rfl
  apply Instruction.link (ops := rv_ops% scale) (by kernel_rfl)
  erw [Segment.shl (l.tag <<< 3) (by exact congrArg (fun x : PAddr => x <<< 3) current),
    Segment.add l.factor (by exact sum),Steps.addi (l.factor + 3)]
  rfl

theorem shiftRun (current : s.regs.get 12 = l.tag) (start : s.regs.get 14 = va) :
    Early.run scalePC s (scale ++ shift) imageBank = some (indexPC,shifted s l va) := by
  refine Early.run_chain (scaleRun current) ?_
  apply Instruction.link (ops := rv_ops% shift) (by kernel_rfl)
  erw [Steps.alu (Check.shiftedLevel (.large l) va) (by
    change s.regs.get 14 >>> Sail.BitVec.extractLsb (l.factor + 3) 5 0 = _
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

def arguments (s : State) (a va : PAddr) (d : Nat) (l : Depth) :=
  fetched (chosen (compared s l) l d) a va

def resultAt (s : State) (a va : PAddr) (d : Nat) (l : Depth) (i : Nat) :=
  located (shifted (arguments s a va d l) l va) a i

theorem executeAt (h : ReadyAt s a d l va i) :
    Early.run comparePC s compareSites imageBank = some (exitPC,resultAt s a va d l i) := by
  have cmp := compareRun h.current h.request
  have pick := selectRun (s := compared s l) (l := l) (d := d) rfl h.maximum h.cursor
  have get := guardRun (s := chosen (compared s l) l d) (l := l) (d := d) (a := a) (va := va)
    h.cursor rfl h.guard
  have scalePath := shiftRun (s := arguments s a va d l) (l := l) (va := va) rfl rfl
  have pos := locateRun (s := shifted (arguments s a va d l) l va) (a := a) (i := i)
    rfl h.index h.bias h.aligned
  exact Early.run_chain (Early.run_chain cmp (Early.run_chain pick get)) (Early.run_chain scalePath pos)

theorem postAt (h : ReadyAt s a d l va i) :
    PostAt s (resultAt s a va d l i) a d l i := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,h.bound,?_,rfl⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,b,c,d,e⟩ := hk
  simp only [resultAt,located,shifted,scaled,arguments,fetched,chosen,compared,
    State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d,
    ite_eq_right e]

/-- At the first visit the descriptor is the guard selected by the
constructor. Later visits only need the guard at their current depth. -/
theorem Ready.atCompare (h : Ready s a d limit va i) :
    ReadyAt (initial s d) a d (first limit) va i := by
  refine ⟨h.cursor,h.current.trans (Enter.firstTag limit).symm,?_,h.bias,rfl,
    Check.Guard.ofObject h.object,h.aligned,h.index,h.bound⟩
  rw [Enter.firstTag]
  exact h.request

def result (s : State) (a limit va : PAddr) (d i : Nat) :=
  resultAt (initial s d) a va d (first limit) i

theorem execute (h : Ready s a d limit va i) :
    Early.run entry s sites imageBank = some (exitPC,result s a limit va d i) := by
  rw [sites,List.append_assoc init compareLevel _,List.append_assoc init _ _]
  exact Early.run_chain (initRun h) (executeAt h.atCompare)

theorem post (h : Ready s a d limit va i) :
    Post s (result s a limit va d i) a d limit i := by
  have done := postAt h.atCompare
  refine ⟨done.descriptor,done.address,done.guard.trans (Check.firstGuard _ _),done.table,done.index,
    done.keeps 18 (by decide),done.keeps 19 (by decide),done.bound,done.keeps 23 (by decide),
    done.keeps 24 (by decide),done.keeps 25 (by decide),done.keeps 26 (by decide),?_,done.mem⟩
  intro k hk
  have hit : k ∉ [10,12,13,14,15] := by
    intro bad
    exact hk (List.mem_append_left [18,19,23,24,25,26] bad)
  refine (done.keeps k hit).trans ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  obtain ⟨a,_,_,_,_,f,g,h,i,j,l⟩ := hk
  simp only [initial,initialAt,State.set,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right f,
    ite_eq_right g,ite_eq_right h,ite_eq_right i,ite_eq_right j,ite_eq_right l]

end M0.Runtime.Kspace.Table.DirectMap.Down
