import M0.Runtime.Kspace.Table.Dispatch.Proof
import M0.Runtime.Kspace.Refill.Return

/-! Link a result to the constructor without prescribing the page,
the transfer size or either of the allocator's internal pool totals. -/
namespace M0.Runtime.Kspace.Table.Dispatch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
variable {s u t : State} {hit : Bool} {b : BootConfig}

theorem subset (hit : Bool) : code (sites hit) ⊆ rows := by
  intro i hi
  cases hit <;> simp only [rows,sites,ite_true,Bool.false_eq_true,ite_false,code,
    List.map_append,List.mem_append] at hi ⊢ <;> grind only

theorem ready {y old} (out : Refill.Returned b u s y old) :
    s.regs.get 10 = (if Refill.success b then 1 else 0) ∧
    (Refill.granted b → s.regs.get 11 = Refill.block b) ∧ s.regs.get 2 = Next.tableSP := by
  obtain ⟨_,_,_,_,delivered⟩ := out.trace
  obtain ⟨tag,addr,_,regs⟩ := delivered.result
  exact ⟨by simpa only [Refill.success,decide_eq_true_eq] using tag,addr,regs 2 (by decide)⟩

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

theorem path (tag : s.regs.get 10 = if hit then 1 else 0) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (exitPC hit) (t.own cpu) ∧ Post s t hit := by
  obtain ⟨t,trace,done⟩ := run tag
  have step := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ trace
  exact ⟨t,Replay.Program.embedTransition step (subset hit),done⟩

theorem valid (tag : s.regs.get 10 = if hit then 1 else 0) :
    (contract (GF := GF) cpu s hit).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run tag)

end M0.Runtime.Kspace.Table.Dispatch
