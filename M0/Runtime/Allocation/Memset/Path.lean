import M0.Runtime.Allocation.Memset.Proof

/-! From the eight decoded blocks to the local MachCSL path. -/
namespace M0.Runtime.Allocation.Memset
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

open Iris

variable {bank : RamBank} {pc pf : PAddr} {n : Nat} {s t : State}

private theorem Site.basic (site : Site pc) :
    ∃ xs : List Early.Site, program.lookup pc = some (Replay.basic pc xs) ∧
      ∀ x ∈ Early.code xs, x ∈ rows := by
  cases site with
  | length =>
    refine ⟨b660.sites.getD [],by kernel_rfl,?_⟩
    intro x hx
    simp only [rows,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (hx)))))))
  | align =>
    refine ⟨b661.sites.getD [],by kernel_rfl,?_⟩
    intro x hx
    simp only [rows,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hx))))))
  | prepare =>
    refine ⟨b662.sites.getD [],by kernel_rfl,?_⟩
    intro x hx
    simp only [rows,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inr hx)))))
  | spread =>
    refine ⟨b663.sites.getD [],by kernel_rfl,?_⟩
    intro x hx
    simp only [rows,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr hx))))
  | store =>
    refine ⟨b664.sites.getD [],by kernel_rfl,?_⟩
    intro x hx
    simp only [rows,List.mem_append]
    exact .inl (.inl (.inl (.inr hx)))
  | done =>
    refine ⟨b665.sites.getD [],by kernel_rfl,?_⟩
    intro x hx
    simp only [rows,List.mem_append]
    exact .inl (.inl (.inr hx))
  | exit =>
    refine ⟨b666.sites.getD [],by kernel_rfl,?_⟩
    intro x hx
    simp only [rows,List.mem_append]
    exact .inl (.inr hx)
  | ret =>
    refine ⟨b667.sites.getD [],by kernel_rfl,?_⟩
    intro x hx
    simp only [rows,List.mem_append]
    exact .inr hx

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
  [CurCtx] {cfg : MConf} {K : IProp GF}

theorem Trace.path (h : Trace bank pc s n pf t) (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : bank.Within machine.ram) (access : Mapped.Access cpu cfg K) :
    Binary.path phys K cpu cfg pc (s.own cpu) rows pf (t.own cpu) := by
  induction h with
  | nil =>
    exact Replay.Program.embedTransition (Binary.done cpu cfg _ _) (by simp)
  | step site h =>
    obtain ⟨xs,lookup,subset⟩ := site.basic
    rw [Replay.Program.step,lookup,Option.bind_some] at h
    exact Replay.Program.embedTransition
      (Early.run_pathWith covered cpu cfg hc access _ _ xs _ _ h) subset
  | append _ _ first second =>
    apply Replay.Program.embedTransition (first.append second)
    intro x hx
    exact (List.mem_append.mp hx).elim id id

end M0.Runtime.Allocation.Memset
