import M0.Runtime.Kspace.Cache.Complete.Proof
import M0.Runtime.Kspace.Cache.Batch.Link
import M0.Runtime.Kspace.Cache.Debit.Link
import M0.Runtime.Kspace.Cache.Restore.Link

/-! The cache, conditional atomic update and return share the same
virtual mapping and CPU state. Both paths return to the saved ra. -/
namespace M0.Runtime.Kspace.Cache.Complete
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000
open Iris.BI Iris.ProofMode
variable {s t u v : State} {r : RegMap} {a old : PAddr} {hit : Bool}

theorem ready (q : RegMap) (cache : Batch.Ready s KA.frameCache a hit)
    (gp : s.regs.get 3 = KA.cpuLocal) (size : s.regs.get 8 = 4096) (off : s.regs.get 9 = 0)
    (sp : s.regs.get 2 = Next.allocSP) (saved : Restore.Saved (Restore.caller q) Next.allocSP s.mem)
    (current : Word s.mem (KA.highPA KA.currentCpu) 4 0) (count : Word s.mem Feed.counter 8 old) :
    Ready (Restore.caller q) s a old hit := by
  refine ⟨cache,gp,size,off,?_,?_,?_,current,count⟩ <;> rw [sp]
  · change Next.allocSP + 48 = Next.tableSP
    kernel_rfl
  · exact saved
  unfold Outside
  decide +kernel

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K)

include hc bank access

theorem account (h : Ready r s a old hit) (cache : Batch.Post s u KA.frameCache a hit) :
    ∃ v, Binary.path phys K cpu cfg (Batch.exitPC hit) (u.own cpu) Debit.rows Restore.entry
      (v.own cpu) ∧ Accounted u v old hit := by
  cases hit
  · exact ⟨u,Replay.Program.embedTransition (Binary.done cpu _ _ _) (List.nil_subset _),skipped h cache⟩
  obtain ⟨v,path,out⟩ := Debit.run cpu hc bank access (debit h cache)
  exact ⟨v,path,charged out⟩

theorem run (h : Ready r s a old hit) :
    ∃ t, Binary.path phys K cpu cfg Batch.entry (s.own cpu) rows (Restore.exitPC r) (t.own cpu) ∧
      Post r s t a old hit := by
  obtain ⟨u,path,cache⟩ := Batch.run h.cache
  obtain ⟨v,step,charged⟩ := account cpu hc bank access h cache
  obtain ⟨t,last,out⟩ := Restore.run (restore h cache charged)
  have pop := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ last
  exact ⟨t,((path.path cpu hc bank access).append step).append pop,post cache charged out⟩

theorem valid (h : Ready r s a old hit) :
    (contract cpu r s a old hit).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Cache.Complete
