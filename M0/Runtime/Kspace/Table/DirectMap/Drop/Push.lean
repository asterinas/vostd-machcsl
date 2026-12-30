import M0.Runtime.Kspace.Table.DirectMap.Drop.Clear

/-! The direct-map caller passes the cursor, and the destructor
selects a bounded range of inactive slots using the current level. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.New
open PadIntegral (Read)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u : State} {a limit ra : PAddr} {d i : Nat} {m n : Memory}

open PadIntegral (literal branch)

def callPC := rv_pc% KA.initKernelTable [160]

def called (s : State) (d : Nat) :=
  ((s.set 10 (base d)).set 1 (PcRel.upper callPC bodyPC)).set 1 returnPC

theorem callRun (stack : s.regs.get 2 = Stack.addr d) :
    Early.run entry s call imageBank = some (bodyPC,called s d) := by
  apply Instruction.link (ops := rv_ops% call) (by kernel_rfl)
  erw [Steps.addi (base d) (by exact congrArg (· + 48) stack),
    PadIntegral.core 1 (PcRel.upper callPC bodyPC)]
  kernel_rfl

theorem pushRun (h : Ready s d a limit) :
    Early.run bodyPC s push imageBank = some (currentPC,spilled s d) := by
  have slot := (spillSlot h.room h.depth).1
  have ptr : Stack.addr d + (-16) + 8 = saved d := by rw [saved,BitVec.add_assoc]; rfl
  apply Instruction.link (ops := rv_ops% push) (by kernel_rfl)
  erw [PadIntegral.adjust (Stack.addr d + (-16)) (by exact congrArg (· + (-16)) h.stack),
    Segment.store (op := .sd) (va := saved d) slot.1 (h.space slot.2) (s.regs.get 1)
      (by exact ptr) (by kernel_rfl)]
  rfl

def slotIndex (limit : PAddr) := BitVec.ofNat 64 (Pack.selected limit)

theorem degree (limit : PAddr) :
    Load.lbu.extend (Cursor.Lock.byteLevel limit) = Cursor.level limit ∧
    Cursor.level limit + (-1) = slotIndex limit ∧
    bcond .BEQ (slotIndex limit) 0 = false ∧
    bcond .BLTU 4 (slotIndex limit) = false ∧
    bcond .BEQ (slotIndex limit) 4 = false ∧
    slotIndex limit <<< 4 = BitVec.ofNat 64 (16 * Pack.selected limit) := by
  unfold Cursor.Lock.byteLevel Cursor.level slotIndex Pack.selected
  split <;> decide +kernel

def bounded (s : State) (limit : PAddr) :=
  ((s.set 11 (Cursor.level limit)).set 12 (slotIndex limit)).set 13 4

def start (s : State) (d : Nat) (limit : PAddr) :=
  let t := (s.set 13 (Cursor.level limit <<< 4)).set 13 ((Cursor.level limit <<< 4) + base d)
  (t.set 13 (tag d (Pack.selected limit - 1))).set 14 (base d + (-16))

def initial (s : State) (d : Nat) (limit : PAddr) :=
  start (bounded (spilled s d) limit) d limit

def cleared (s : State) (d : Nat) (limit : PAddr) :=
  (initial s d limit).set 13 (base d + (-16))

theorem boundsRun (cursor : s.regs.get 10 = base d)
    (current : Read imageBank s.mem (base d + 105) 1 (Cursor.Lock.byteLevel limit)) :
    Early.run currentPC s bounds imageBank = some (initPC,bounded s limit) := by
  obtain ⟨byte,index,ne,le,_⟩ := degree limit
  apply Instruction.link (ops := rv_ops% bounds) (by kernel_rfl)
  erw [PadIntegral.load (op := .lbu) current (by exact congrArg (· + 105) cursor),byte,
    Steps.addi (slotIndex limit) (by exact index),
    branch (dest := takePC) false (by decide +kernel) (by exact ne) (by kernel_rfl),
    literal 4,branch (dest := overflowPC) false (by decide +kernel) (by exact le) (by kernel_rfl)]
  rfl

theorem setupRun (cursor : s.regs.get 10 = base d) (level : s.regs.get 11 = Cursor.level limit) :
    Early.run initPC s setup imageBank = some (clearPC,start s d limit) := by
  have sum : (Cursor.level limit <<< 4) + s.regs.get 10 = (Cursor.level limit <<< 4) + base d := by
    rw [cursor]
  have addr : (Cursor.level limit <<< 4) + base d + (-32) = tag d (Pack.selected limit - 1) := by
    rw [BitVec.add_comm _ (base d),BitVec.add_assoc,tag]
    unfold Cursor.level Pack.selected
    split <;> rfl
  apply Instruction.link (ops := rv_ops% setup) (by kernel_rfl)
  erw [Segment.shl (Cursor.level limit <<< 4) (by exact congrArg (fun v : PAddr => v <<< (4 : Nat)) level),
    Segment.add ((Cursor.level limit <<< 4) + base d) (by exact sum),
    Steps.addi (tag d (Pack.selected limit - 1)) (by exact addr),
    Steps.addi (base d + (-16)) (by exact congrArg (· + (-16)) cursor)]
  rfl

theorem prepareRun (h : Ready s d a limit) (cursor : s.regs.get 10 = base d) :
    Early.run bodyPC s (before ++ visits (Pack.selected limit)) imageBank =
      some (checkPC,cleared s d limit) := by
  obtain ⟨va,obj⟩ := h.object
  have keep := afterSpill h.room h.depth obj
  have test := boundsRun (s := spilled s d) cursor keep.current
  have init := setupRun (s := bounded (spilled s d) limit) (limit := limit) cursor rfl
  have first := Early.run_chain (pushRun h) (Early.run_chain test init)
  have pos := (selectedBound limit).1
  have rest := clearRun (s := initial s d limit) (i := Pack.selected limit - 1) keep
    rfl rfl (by omega)
  rw [Nat.sub_add_cancel pos] at rest
  exact Early.run_chain first rest

end M0.Runtime.Kspace.Table.DirectMap.Drop
