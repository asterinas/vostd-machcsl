import M0.Runtime.FrameAllocator.Account.Proof
import M0.Runtime.FrameAllocator.Release.Link
import M0.Runtime.FrameAllocator.Feed.Link
import M0.Runtime.FrameAllocator.Choose.Link

/-! Re-enter the shared formatter with the live translation token.
The two words reloaded by the caller come from the range just logged. -/
namespace M0.Runtime.FrameAllocator.Account
open MachCSL LeanRV64D M0.Early M0.Mapped Format Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem available :
    Early.code Console.Unlock.sites ++ Console.allocatorCode ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro s h
  rcases List.mem_append.mp h with h|h <;>
    simp only [Console.reservedCode,List.mem_append,h,true_or,or_true]

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {cfg : MConf} {vec : PAddr} {F K : IProp GF} {img : Image}
    {q r s : State} {lo hi : PAddr}

theorem valid {fresh : Bool} (h : Console.Log.Session cpu cfg K vec F img) (code : ImageOK img)
    (gp : q.regs.get 3 = KA.cpuLocal) (g : Feed.Globals img q.mem fresh) (ordered : lo ≤ hi)
    (record : Feed.Log.Post q r lo hi) (log : WriteLog.Post r s lo hi)
    (stack : Framed s.mem) (range : Buddy.Range lo (hi-lo)) :
    windows img Console.program.rows ∗ sConf cpu (DFrac.own 1) cfg ∗ clockCells cpu ∗
      pcIs cpu KA.fmtWrite ∗ K ∗ s.own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt K cpu cfg Insert.entry
        iprop(∃ t : State, ⌜Post img q s t lo hi fresh⌝ ∗ t.own cpu ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  have call := Console.Log.allocator h log stack code.text code.dots (log.ro (g.log record).ro)
  have ok := Early.codeOK_subset img h.code.programCode.instructions available
  rw [codeOK_append,Bool.and_eq_true] at ok
  have bank := Console.imageWithin
  have access := h.access _ h.cfg
  unfold Binary.resumeAt at call ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HK,Hs,Htrap,HF,HΦ⟩
  iapply call
  iframe Hw Hc Hclk Hp HK Hs Htrap HF
  iintro Hc Hclk Hp HK ⟨%u,%back,Hu,Htrap,HF⟩
  icases Replay.Program.subsetWindows (GF := GF) img available $$ Hw with Hfull
  icases windows_append img _ _ $$ Hfull with ⟨Hun,Hmore⟩
  have release := Release.valid cpu h.cfg bank access (Release.ready record.ra log back.toReturned) img ok.1
  dsimp only [Release.contract,Segment.contract,WriteLog.Place.ra] at release
  rw [show Console.Unlock.entry = Console.loggedPC from rfl] at release
  unfold Binary.resumeAt at release
  iapply release
  iframe Hun Hc Hclk Hp HK Hu
  iintro Hc Hclk Hp HK ⟨%v,%out,Hv⟩
  have done := Release.done log back.toReturned out
  obtain ⟨w,run,dispatch⟩ := Feed.run (done.ready record g code.method ordered)
  have path := Early.run_pathWith bank cpu cfg h.cfg access _ _ _ _ _ run
  obtain ⟨t,step,add⟩ := Add.path cpu h.cfg bank access (Add.ready gp g record done dispatch)
  have live : ReadOnly img v.mem := (done.globals (g.log record)).ro
  have ro : ReadOnly img w.mem := by rw [dispatch.mem]; exact live
  have ready := Split.ready add range code.buddy (add.ro ro)
  have splitStep := Split.postOf ready
  obtain ⟨z,route,order⟩ := Choose.execute
    (Choose.ready splitStep.loop range code.buddy (splitStep.ro (add.ro ro)))
  have setup := Route.path cpu h.cfg bank access ((Route.exactRun (Split.run ready)).append route)
  have idle : Report.Word z.mem buddyLockPA 4 0 := by
    rw [order.mem]
    apply splitStep.writes.keep _ (by decide +kernel)
    apply add.keep
    rw [dispatch.mem]
    exact (done.globals (g.log record)).idle
  have space : Walk.StackSpace z.mem := by
    rw [order.mem]
    exact fun hit => splitStep.writes.has (add.space hit)
  obtain ⟨last,invoke,arrived⟩ := Chunk.invoke cpu h.cfg bank access order range space
    idle
  have resume := ((path.append step).append setup).append invoke img ok.2
  unfold Chunk.invokeRows at resume
  rw [← Console.accountCode,← Console.allocatorCode] at resume
  unfold Binary.resumeAt at resume
  iapply resume
  iframe Hmore Hc Hclk Hp HK Hv
  iintro Hc Hclk Hp HK Ht
  iapply HΦ $$ Hc Hclk Hp HK
  iexists last
  iframe Ht Htrap HF
  ipureintro
  exact ⟨r,u,v,w,t,_,z,g,record,log,back,out,dispatch,add,splitStep,order,arrived⟩

end M0.Runtime.FrameAllocator.Account
