import M0.Runtime.Kspace.Cache.Debit.Proof

/-! On the boot CPU, call the shared current_racy proof and apply
the same atomic update used to register free memory. -/
namespace M0.Runtime.Kspace.Cache.Debit
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata FrameAllocator
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} {s : State} {bytes old : PAddr}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem run (h : Ready s bytes old) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows exitPC (t.own cpu) ∧
      Post s t bytes old := by
  have first := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (callRun s)
  have current : Current.Ready (saved s) resumePC 0 :=
    Current.primary rfl (by decide +kernel) h.gp h.current
  obtain ⟨u,helper,id⟩ := Current.path cpu hc bank access current
  have size : u.regs.get 8 = bytes := (id.keeps 8 (by decide)).trans h.amount
  have route := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (selectRun id.value size)
  have count : Word (selected u bytes).mem Feed.counter 8 old := by
    change Word u.mem _ _ _
    rw [id.mem]
    exact h.counter
  have debit := Add.countAt cpu hc access atomicPC atomic 10 11
    (s := selected u bytes) (bytes := -bytes) rfl rfl count
  have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (restoreRun (Add.counted (selected u bytes) (-bytes) old))
  exact ⟨_,((first.append helper).append (route.append debit)).append last,post h id⟩

theorem valid (h : Ready s bytes old) :
    (contract (GF := GF) cpu s bytes old).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Cache.Debit
