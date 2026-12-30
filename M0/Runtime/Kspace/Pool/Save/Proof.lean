import M0.Runtime.Kspace.Pool.Save.Spec
import M0.Runtime.Metadata.Steps
import M0.Code.Project
import M0.Layout.PcRel

/-! The spill addresses depend on the decoded frame adjustment. Both
PC-relative address pairs are checked before the live gp is added to
the section offset. Only the final specialization needs the boot gp. -/
namespace M0.Runtime.Kspace.Pool.Save
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow
open PadIntegral (adjust move core)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private def locateOps : List Instruction := rv_ops% locate
private def ops : List Instruction :=
  ⟨entry,storePC,.core (.simple (.addi 2 2 frameShift))⟩ ::
    (storeOps storePC slots ++ locateOps)

def result (r : RegMap) (base : PAddr := Pool.stack) :=
  let q := (((r.set 2 base).set 8 (r.get 11)).set 21 (r.get 3))
  let q := (q.set 11 (PcRel.upper (rv_pc% KA.poolAlloc [11]) KA.cpuLocal)).set 12
    (PcRel.upper (rv_pc% KA.poolAlloc [12]) KA.localPool)
  let q := ((q.set 11 KA.cpuLocal).set 12 KA.localPool).set 12 (KA.localPool - KA.cpuLocal)
  q.set 21 (CpuLocal.address (r.get 3) KA.cpuLocal KA.localPool)

variable {s : State}

theorem executeAt {base : PAddr} (sp : s.regs.get 2 + frameShift = base)
    (cells : CanStore s.mem (assignments (s.regs.set 2 base) slots)) :
    Early.run entry s sites imageBank =
      some (exitPC,⟨result s.regs base,install s.mem (assignments (s.regs.set 2 base) slots)⟩) := by
  apply Instruction.link (ops := ops) (by kernel_rfl)
  unfold ops
  erw [adjust base sp,push cells]
  rw [show storePC + BitVec.ofNat 64 (slots.length * 2) = locatePC by kernel_rfl]
  unfold locateOps
  erw [move (s.regs.get 11),move (s.regs.get 3),
    core 11 (PcRel.upper (rv_pc% KA.poolAlloc [11]) KA.cpuLocal),
    core 12 (PcRel.upper (rv_pc% KA.poolAlloc [12]) KA.localPool),
    core 11 KA.cpuLocal,core 12 KA.localPool,Steps.sub (KA.localPool - KA.cpuLocal),
    Segment.add (CpuLocal.address (s.regs.get 3) KA.cpuLocal KA.localPool)]
  kernel_rfl

theorem execute (sp : s.regs.get 2 = Next.allocSP) (cells : CanStore s.mem (spills s.regs)) :
    Early.run entry s sites imageBank =
      some (exitPC,⟨result s.regs,install s.mem (spills s.regs)⟩) :=
  executeAt (congrArg (· + frameShift) sp) cells

theorem run (h : Ready s) :
    ∃ t, Early.run entry s sites imageBank = some (exitPC,t) ∧ Post s t := by
  have ok := StackStores.ready (spills s.regs) h.framed.space
  refine ⟨_,execute h.sp ok,rfl,h.gp,rfl,rfl,?_,?_,saved ok ?_,StackStores.footprint _ _ _ _⟩
  · change CpuLocal.address (s.regs.get 3) KA.cpuLocal KA.localPool = _
    rw [h.gp,CpuLocal.primary]
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    obtain ⟨a,b,c,d,e⟩ := hk
    simp only [result,RegMap.get,RegMap.set,ite_eq_right a,ite_eq_right b,ite_eq_right c,
      ite_eq_right d,ite_eq_right e]
  · change (slots.map (fun x => Pool.stack + x.2.signExtend 64)).Pairwise disjoint
    decide +kernel

end M0.Runtime.Kspace.Pool.Save
