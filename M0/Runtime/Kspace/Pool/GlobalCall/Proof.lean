import M0.Code.Project
import M0.Runtime.Kspace.Pool.GlobalCall.Spec
import M0.Runtime.Kspace.Pool.Miss.Frame.Proof
import M0.Runtime.Metadata.Steps

/-! Install both guard fields before the PC-relative call. The caller
provides a nonzero order and writable slots. Each pool uses the same
proof of the thirteen saves and the nonzero-order branch. -/
namespace M0.Runtime.Kspace.Pool.GlobalCall
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {s : State} {base sp : PAddr}

private def regs (r : RegMap) (base : PAddr) :=
  let q := ((r.set 10 0).set 10 (base + 16)).set 11 (r.get 9)
  (q.set 1 (PcRel.upper (rv_pc% KA.poolAlloc [164]) callee)).set 1 returnPC

private def writeGuard (m : Memory) (base sp : PAddr) :=
  put (physical (sp+8)) 1 0 (put (physical sp) 8 (base+8) m)

private def ops : List Instruction := rv_ops% invoke

private theorem execute (h : Ready s base sp) :
    Early.run entry s invoke imageBank = some (callee,⟨regs s.regs base,writeGuard s.mem base sp⟩) := by
  let r := (((s.regs.set 10 0).set 11 (base+8)).set 22 base).set 2 sp
  have path : Early.run entry ⟨r,s.mem⟩ invoke imageBank =
      some (callee,⟨regs r base,writeGuard s.mem base sp⟩) := by
    apply Instruction.link (ops := ops) (by kernel_rfl)
    unfold ops r
    erw [PadIntegral.core 10 0,
      Segment.store (op := .sd) h.slots.ptr h.slots.first (base+8)
        (by change sp + 0#64 = sp; rw [BitVec.add_zero]),
      Segment.store (op := .sb) h.slots.tag (h.slots.flag.put (physical sp) 8 (base+8)) 0,
      Steps.addi (base + 16),PadIntegral.move (s.regs.get 9)]
    kernel_rfl
  unfold r at path
  rwa [set_known _ _ _ h.disabled,set_known _ _ _ h.lock,set_known _ _ _ h.global,
    set_known _ _ _ h.stack] at path

theorem guard (h : Ready s base sp) :
    ∃ t, Early.run entry s invoke imageBank = some (callee,t) ∧ Guard s t base sp := by
  have w := Writes.store s.mem (physical sp) 8 (base+8)
  have flag := Writes.store (put (physical sp) 8 (base+8) s.mem) (physical (sp+8)) 1 0
  have adj := h.slots.adjacent
  refine ⟨_,execute h,h.stack,rfl,rfl,rfl,?_,
    flag.keep (same h.slots.first _) (.inr (Nat.le_of_eq adj.symm)),same (w.has h.slots.flag) _,
    (w.widen (Nat.le_refl _) (by omega)).trans (flag.widen (by omega) (by omega))⟩
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
  simp only [regs,RegMap.get,RegMap.set,ite_eq_right hk.1,ite_eq_right hk.2.1,ite_eq_right hk.2.2]

theorem run (h : Ready s base sp) (nz : s.regs.get 9 ≠ 0)
    (space : FrameAllocator.Framed s.mem)
    (layout : Callee.Frame.Layout Miss.Frame.frameSize (sp + Miss.frameShift)) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s t base sp := by
  obtain ⟨u,call,g⟩ := guard h
  have frame := space.keep g.writes.toShape
  obtain ⟨t,steps,result⟩ := Miss.Frame.runAt (s := u) (pc := callee) (dest := exitPC)
    (base := sp + Miss.frameShift) (size := Miss.Frame.frameSize)
    (push := prologue) (test := check) 0x16a (by kernel_rfl) (by kernel_rfl)
    (by decide +kernel) (by kernel_rfl) (by rw [g.stack]; rfl) layout
    frame.space (by rw [g.order]; exact nz)
  exact ⟨t,Early.run_chain call steps,⟨u,g,result⟩⟩

end M0.Runtime.Kspace.Pool.GlobalCall
