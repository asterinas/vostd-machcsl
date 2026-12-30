import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Scratch
import M0.Runtime.Kspace.Table.DirectMap.PTE.Setup.Flags
import M0.Runtime.PadIntegral.Bitwise

/-! The discriminant chooses the untracked leaf arm. The first
two bytes of the item and its physical address are loaded before the
temporary halfword store, independent of the bytes it overwrites. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Item
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old pa : PAddr}
    {d k : Nat} {n : BitVec 16}

open PadIntegral (literal branch)
open Setup (sp localPA)

def tested (s : State) := s.set 10 1

def fetched (s : State) (limit : PAddr) (pa : PAddr := 0) :=
  let t := ((s.set 13 4).set 14 (first limit).tag).set 15 3
  let t := (t.set 10 pa).set 13 (4 <<< 8)
  (t.set 13 (joined limit)).set 11 1

def decoded (s : State) (d : Nat) (limit : PAddr) (pa : PAddr := 0) : State :=
  ⟨(fetched (tested s) limit pa).regs,scratch s.mem d limit⟩

theorem testRun (tag : s.regs.get 13 = 1) (kind : s.regs.get 14 = 1) :
    Early.run entry s test imageBank = some (readPC,tested s) := by
  have table : bcond .BEQ (s.regs.get 13) 0 = false := by rw [tag]; decide
  have none : bcond .BNE (s.regs.get 14) 1 = false := by rw [kind]; decide
  apply Instruction.link (ops := rv_ops% test) (by kernel_rfl)
  erw [branch (dest := tablePC) false (by decide +kernel) (by exact table) (by kernel_rfl),
    literal 1,branch (dest := absentPC) false (by decide +kernel) (by exact none) (by kernel_rfl)]
  rfl

theorem fetchRun (base : s.regs.get 12 = Stack.addr d + 208) (present : s.regs.get 11 = 1)
    (request : Enter.Request s.mem d limit pa) (bytes : Setup.Flags s.mem d) :
    Early.run readPC s fetch imageBank = some (savePC,fetched s limit pa) := by
  have off (i : Nat) :
      s.regs.get 12 + BitVec.ofNat 64 i = Stack.addr d + BitVec.ofNat 64 (208 + i) := by
    rw [base,BitVec.add_assoc,BitVec.ofNat_add]; rfl
  have tag : s.regs.get 11 &&& 1 = 1 := by rw [present]; rfl
  apply Instruction.link (ops := rv_ops% fetch) (by kernel_rfl)
  erw [PadIntegral.load (op := .lbu) bytes.low (by exact off 2),
    PadIntegral.load (op := .lbu) request.level (by exact off 1),
    PadIntegral.load (op := .lbu) bytes.high (by exact off 3),
    PadIntegral.load (op := .ld) request.address (by exact off 8),
    Segment.shl (4 <<< 8),PadIntegral.combine (joined limit),
    Pool.Transfer.Caller.andi 1 (by exact tag)]
  rfl

theorem saveRun (layout : Setup.Layout d) (space : Walk.StackSpace s.mem)
    (stack : s.regs.get 2 = sp d) (pair : s.regs.get 13 = joined limit)
    (flag : s.regs.get 15 = 3) :
    Early.run savePC s save imageBank = some (stagePC,State.mk s.regs (scratch s.mem d limit)) := by
  have slot := layout.localRoom.slot 8
  have ok : Has s.mem (localPA d 8) 2 := Segment.narrow (space slot.1.2) (by decide)
  have flagSlot := Invoke.single layout.localRoom space 10
  have start := Writes.store s.mem (localPA d 8) 2 (half limit)
  have z : Store.sb.value (s.regs.get 15) = 3 := by rw [flag]; rfl
  apply Instruction.link (ops := rv_ops% save) (by kernel_rfl)
  erw [Segment.store (op := .sh) (va := sp d + 8) (legalHalf slot.1.1) ok (half limit)
      (by exact congrArg (· + 8) stack) (by exact congrArg Store.sh.value pair),
    Segment.store (op := .sb) (va := sp d + 10) flagSlot.ok (start.has flagSlot.space) 3
      (by exact congrArg (· + 10) stack) (by exact z)]
  rfl

theorem decodeRun (h : Ready s d limit pa) (bytes : Setup.Flags s.mem d) :
    Early.run entry s decode imageBank = some (stagePC,decoded s d limit pa) := by
  have read := fetchRun (s := tested s) (d := d) (limit := limit) h.item h.present h.request bytes
  have put := saveRun (s := fetched (tested s) limit pa) (limit := limit) h.layout h.space
    h.stack rfl rfl
  exact Early.run_chain (Early.run_chain (testRun h.tag h.kind) read) put

end M0.Runtime.Kspace.Table.DirectMap.PTE.Item
