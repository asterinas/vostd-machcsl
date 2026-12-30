import M0.Runtime.Kspace.Table.DirectMap.PTE.Item.Decode

/-! Recover the unpacked level and flags. The present, untracked
case masks bit 6 of the kind and bypasses the tracked-page branch. -/
namespace M0.Runtime.Kspace.Table.DirectMap.PTE.Item
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open PadIntegral (Read)
open Cursor.Dfs.Start (Depth)

variable {b : BootConfig} {s t u v : State} {m m' : Memory} {a limit old pa : PAddr}
    {d k : Nat} {n : BitVec 16}

open Setup (sp)

def staged (s : State) (d : Nat) (limit : PAddr) :=
  let t := (s.set 12 2).set 11 (first limit).tag
  (t.set 13 (sp d + 9)).set 12 2

def recovered (s : State) := (s.set 14 4).set 13 3

def current (s : State) (d : Nat) (limit : PAddr) (pa : PAddr := 0) :=
  recovered (staged (decoded s d limit pa) d limit)

theorem stageRun (stack : s.regs.get 2 = sp d) (item : s.regs.get 12 = Stack.addr d + 208)
    (tag : s.regs.get 11 = 1) (bytes : BytesReady s.mem d limit) :
    Early.run stagePC s stage imageBank = some (recoverPC,staged s d limit) := by
  have skip : bcond .BEQ (s.regs.get 11) 0 = false := by rw [tag]; decide
  have addr : s.regs.get 12 + 4 = Stack.addr d + 212 := by rw [item,BitVec.add_assoc]; rfl
  apply Instruction.link (ops := rv_ops% stage) (by kernel_rfl)
  erw [PadIntegral.branch (dest := trackedPC) false (by decide +kernel) (by exact skip) (by kernel_rfl),
    PadIntegral.load (op := .lbu) bytes.kind (by exact addr),
    PadIntegral.load (op := .lbu) bytes.level (by exact congrArg (· + 8) stack),
    Steps.addi (sp d + 9) (by exact congrArg (· + 9) stack),
    Pool.Transfer.Caller.andi 2 (by kernel_rfl),Steps.jump recoverPC]
  rfl

theorem recoverRun (base : s.regs.get 13 = sp d + 9) (bytes : BytesReady s.mem d limit) :
    Early.run recoverPC s recover imageBank = some (pagePC,recovered s) := by
  have point : s.regs.get 13 + 0#64 = sp d + 9 := by rw [base,BitVec.add_zero]
  have succ : s.regs.get 13 + 1 = sp d + 10 := by rw [base,BitVec.add_assoc]; rfl
  apply Instruction.link (ops := rv_ops% recover) (by kernel_rfl)
  erw [PadIntegral.load (op := .lbu) bytes.low (by exact point),
    PadIntegral.load (op := .lbu) bytes.high (by exact succ)]
  rfl

theorem unpackRun (h : Ready s d limit pa) (bytes : BytesReady (scratch s.mem d limit) d limit) :
    Early.run stagePC (decoded s d limit pa) unpack imageBank = some (pagePC,current s d limit pa) := by
  have start := stageRun (s := decoded s d limit pa) (d := d) (limit := limit)
    h.stack h.item rfl bytes
  have last := recoverRun (s := staged (decoded s d limit pa) d limit) (d := d) (limit := limit)
    rfl bytes
  exact Early.run_chain start last

end M0.Runtime.Kspace.Table.DirectMap.PTE.Item
