import M0.Runtime.Kspace.Table.Boot.KernelOnce.Slow
import M0.Runtime.Format.KernelFields.Static
import M0.Runtime.Metadata.Borrow.Preserve

/-! Read the linked BSS byte, follow the not-yet-initialized branch
and transfer the actual s0 word to the Once slow path. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelOnce
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Pool.Transfer (Slots)
open Report (Word)
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

open KernelFields (tablePA tableVA)

variable {s t u : State} {d : Nat} {va pa ra value : PAddr}

def loaded (s : State) :=
  ((s.set 10 (PcRel.upper entry (tableVA+8))).set 10 0).set 11 2

def invoked (s : State) :=
  let t := ((loaded s).set 10 (PcRel.upper slowPC tableVA)).set 10 tableVA
  let t := t.set 11 (s.regs.get 8)
  (t.set 1 (PcRel.upper (rv_pc% KA.initKernelTable [573]) KA.kernelTableSlow)).set 1 backPC

def called (s : State) :=
  (s.set 1 (PcRel.upper releasePC KA.decGuard)).set 1 (rv_pc% KA.initKernelTable [531])

theorem location : Location tableVA tablePA := by constructor <;> decide +kernel

theorem probeRun (z : Word s.mem (tablePA+8) 1 0) :
    Early.run entry s probe imageBank = some (slowPC,loaded s) := by
  have read : Read imageBank s.mem (tableVA+8) 1 0 := by
    refine ⟨location.flag,?_⟩
    rw [location.status]
    exact z
  have address : PcRel.upper entry (tableVA+8) +
      (PcRel.lo12 entry (tableVA+8)).signExtend 64 = tableVA+8 := by decide +kernel
  apply Instruction.link (ops := rv_ops% probe) (by kernel_rfl)
  erw [PadIntegral.core 10 (PcRel.upper entry (tableVA+8)),
    PadIntegral.load (op := .lb) read (by exact address),PadIntegral.literal 2]
  kernel_rfl

theorem callRun (s : State) :
    Early.run slowPC (loaded s) call imageBank = some (KA.kernelTableSlow,invoked s) := by
  have address : PcRel.upper slowPC tableVA +
      (PcRel.lo12 slowPC tableVA).signExtend 64 = tableVA := by decide +kernel
  apply Instruction.link (ops := rv_ops% call) (by kernel_rfl)
  erw [PadIntegral.core 10 (PcRel.upper slowPC tableVA),Steps.addi tableVA (by exact address),
    PadIntegral.move (s.regs.get 8),PadIntegral.core 1
      (PcRel.upper (rv_pc% KA.initKernelTable [573]) KA.kernelTableSlow)]
  kernel_rfl

theorem leaveRun (s : State) :
    Early.run backPC s leave imageBank = some (releasePC,s) := by kernel_rfl

theorem guardRun (s : State) :
    Early.run releasePC s guard imageBank = some (KA.decGuard,called s) := by kernel_rfl

structure Input (s : State) (d : Nat) : Prop where
  room : Room d
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  gp : s.regs.get 3 = KA.cpuLocal
  tableEmpty : Word s.mem tablePA 8 0
  tableFlag : Word s.mem (tablePA+8) 4 0
  guardWord : Has s.mem preemptPA 4

structure Result (s t : State) (d : Nat) : Prop extends
    Published s.mem t.mem d tablePA (s.regs.get 8) where
  stack : t.regs.get 2 = Stack.addr d
  gp : t.regs.get 3 = KA.cpuLocal
  ra : t.regs.get 1 = rv_pc% KA.initKernelTable [531]
  root : t.regs.get 8 = s.regs.get 8
  space : Walk.StackSpace t.mem
  guardWord : Has t.mem preemptPA 4

theorem Input.ready (h : Input s d) :
    Ready (invoked s) d tableVA tablePA (s.regs.get 8) backPC :=
  ⟨h.room,h.stack,h.space,location,rfl,rfl,
    by change jumpPc backPC = backPC; decide +kernel,⟨_,h.tableEmpty⟩,h.tableFlag⟩

theorem Input.finish (h : Input s d) (out : Post (invoked s) t d tablePA (s.regs.get 8)) :
    Result s (called t) d := by
  obtain ⟨_,push,change⟩ := out.writes
  have shape := push.toShape.trans change.toShape
  exact ⟨out.toPublished,(out.restored 2 (by decide)).trans h.stack,
    (out.restored 3 (by decide)).trans h.gp,rfl,out.restored 8 (by decide),
    fun ok => shape.has (h.space ok),shape.has h.guardWord⟩

theorem Result.keep (h : Result s t d) (room : Room d)
    {a : PAddr} {k : Nat} {v : BitVec (8*k)} (w : Word s.mem a k v)
    (above : initStackPA.toNat + d ≤ a.toNat) (outside : apart tablePA 12 a k) :
    Word t.mem a k v := by
  obtain ⟨_,push,change⟩ := h.writes
  exact change.keep (push.keep w (.inl (by rw [room.endAt]; exact above))) outside

end M0.Runtime.Kspace.Table.Boot.KernelOnce
