import M0.Runtime.FrameAllocator.Add.Spec
import M0.Runtime.FrameAllocator.Current.Spec

/-! Preserve the caller registers on the real stack, then call
current_racy with SIE already clear. The zero result selects the
CPU-local counter without consulting the secondary CPU table. -/
namespace M0.Runtime.FrameAllocator.Add
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000

theorem layout : Callee.Layout sp := by constructor <;> decide +kernel
theorem decoded : push.map Site.instruction = Callee.pushOps entry := by kernel_rfl

def pushed (s : State) (bytes : PAddr) := (Callee.pushed sp s).set 8 bytes

def called (s : State) (lo bytes status : PAddr) :=
  let first := ((pushed s bytes).set 10 status).set 18 0
  ((first.set 9 lo).set 1 (callPC+0x12000)).set 1 resumePC

def selected (s : State) (lo : PAddr) :=
  (((s.set 11 0).set 10 (primaryPC+0x37000)).set 10 counterVA).set 11 lo

variable {s t : State} {lo bytes : PAddr}

theorem pushRun (h : Ready s lo bytes) :
    Early.run entry s (push ++ copy) imageBank = some (csrPC,pushed s bytes) := by
  apply Early.run_chain (Callee.run decoded (congrArg (· + (-128)) h.spAt) h.space layout)
  apply Instruction.link (ops := [⟨copyPC,csrPC,.core (.simple (.add 8 0 12))⟩]) (by kernel_rfl)
  erw [PadIntegral.move bytes (by exact h.size)]
  rfl

theorem callRun (h : Ready s lo bytes) (status : PAddr) :
    Early.run movePC (((pushed s bytes).set 10 status).set 18 0) (move ++ call) imageBank =
      some (Current.entry,called s lo bytes status) := by
  rw [← h.base]
  apply Instruction.link (ops :=
    [⟨movePC,movePC+2,.core (.simple (.add 9 0 11))⟩,
     ⟨movePC+2,movePC+6,.core (.simple (.branch .BEQ 18 0 10))⟩,
     ⟨callPC,callPC+4,.core (.simple (.auipc 1 0x12))⟩,
     ⟨callPC+4,resumePC,.core (.jalr 1 1 0x4d4)⟩]) (by kernel_rfl)
  erw [PadIntegral.move (s.regs.get 11),PadIntegral.branch (dest := callPC) true
    (by decide +kernel) (by rfl) (by kernel_rfl)]
  kernel_rfl

theorem current (h : Ready s lo bytes) (status : PAddr) :
    Current.Ready (called s lo bytes status) resumePC 0 :=
  Current.primary rfl (by decide +kernel) h.gp
    ((Callee.footprint s layout).keep h.current (by decide +kernel))

theorem selectRun (id : t.regs.get 10 = 0) (base : t.regs.get 9 = lo) :
    Early.run resumePC t (route ++ primary) imageBank = some (amoPC,selected t lo) := by
  have step : Early.run resumePC (t.set 10 0) (route ++ primary) imageBank =
      some (amoPC,selected (t.set 10 0) (t.regs.get 9)) := by
    have head : Early.run resumePC (t.set 10 0) route imageBank =
        some (primaryPC,(t.set 10 0).set 11 0) := by kernel_rfl
    apply Early.run_chain head
    apply Instruction.link (ops :=
      [⟨primaryPC,primaryPC+4,.core (.simple (.auipc 10 0x37))⟩,
       ⟨primaryPC+4,primaryPC+8,.core (.simple (.addi 10 10 0x6ac))⟩,
       ⟨primaryPC+8,amoPC,.core (.simple (.add 11 0 9))⟩]) (by kernel_rfl)
    erw [PadIntegral.core 10 (primaryPC+0x37000),PadIntegral.core 10 counterVA,
      PadIntegral.move (t.regs.get 9)]
    rfl
  have same : t.set 10 0 = t := by
    unfold State.set
    rw [set_known _ _ _ id]
  rw [same,base] at step
  exact step

end M0.Runtime.FrameAllocator.Add
