import M0.Runtime.Metadata.Spills
import M0.Runtime.Kspace.Pool.Transfer.Spec
import M0.Runtime.Metadata.Steps
import M0.Code.Project
import M0.Layout.PcRel

/-! Save the incoming return PC and six callee-saved registers.
The global allocation call receives the original source and order.
The PC-relative call must target the linked alloc_chunk instance. -/
namespace M0.Runtime.Kspace.Pool.Transfer
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable {s : State} {src dst sp : PAddr} {k : Nat}

def called (s : State) (src dst sp : PAddr) (k : Nat) : State :=
  let r := (((s.regs.set 2 (frame sp)).set 9 (ord k)).set 8 dst).set 19 src
  let r := (r.set 11 (ord k)).set 1 (PcRel.upper (rv_pc% KA.balanceToLocal [12]) KA.globalAllocChunk)
  ⟨r.set 1 testPC,install s.mem (spills sp s.regs)⟩

theorem saved (l : Slots sp) (space : Walk.StackSpace s.mem) :
    Saved s.regs sp (install s.mem (spills sp s.regs)) :=
  StackStores.spill s.regs (frame sp) slots space l.ready l.apart (by decide +kernel)

private def invokeOps : List Instruction := rv_ops% call
private def ops : List Instruction :=
  ⟨entry,entry+2,.core (.simple (.addi 2 2 (-64)))⟩ ::
    (storeOps (entry+2) slots ++ invokeOps)

theorem startAt (h : Args s src dst sp k) (space : Walk.StackSpace s.mem) (l : Slots sp) :
    Early.run entry s startSites imageBank = some (KA.globalAllocChunk,called s src dst sp k) ∧
      Called s (called s src dst sp k) src dst sp k := by
  have cells := StackStores.ready (spills sp s.regs) space l.ready
  refine ⟨?_,rfl,h.fromPool,rfl,rfl,rfl,rfl,rfl,rfl,saved l space,
    StackStores.footprint _ _ _ _ l.bounds⟩
  apply Instruction.link (ops := ops) (by kernel_rfl)
  unfold ops
  unfold spills at cells
  erw [PadIntegral.adjust (frame sp) (by exact congrArg (· + (-64)) h.stack),Borrow.push cells]
  rw [show entry + 2 + BitVec.ofNat 64 (slots.length * 2) = callPC by kernel_rfl]
  unfold invokeOps
  erw [PadIntegral.move (ord k) (by exact h.order),PadIntegral.move dst (by exact h.intoPool),
    PadIntegral.move src (by exact h.fromPool),PadIntegral.move (ord k) (by exact h.order)]
  kernel_rfl

theorem start (h : Args s src dst sp k) (space : Walk.StackSpace s.mem) (l : Slots sp) :
    ∃ t, Early.run entry s startSites imageBank = some (KA.globalAllocChunk,t) ∧
      Called s t src dst sp k := ⟨_,startAt h space l⟩

end M0.Runtime.Kspace.Pool.Transfer
