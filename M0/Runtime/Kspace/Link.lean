import M0.Runtime.Kspace.Proof
import M0.Runtime.Kspace.Record.Link
import M0.Runtime.Kspace.Next.Link
import M0.Runtime.Kspace.Cache.Enter.Link
import M0.Runtime.Kspace.Cache.Preserve
import M0.Runtime.Format.Log.Static

/-! Continue at the exact allocator return. All calls reuse the
same translation token, serial service and original image windows. -/
namespace M0.Runtime.Kspace
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format FrameAllocator

set_option maxRecDepth 65536
set_option maxHeartbeats 3300000

theorem openingRows : Record.rows ++ WriteLog.rows ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro i hi
  simp only [Console.reservedCode,Console.inventoryCode,FirstLog.rows,Console.kspaceCode,
    List.mem_append] at hi ⊢
  grind only

theorem closingRows : Early.code Console.Unlock.sites ++ (Next.rows ++ Cache.Enter.rows) ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro i hi
  simp only [Console.reservedCode,Console.kspaceCode,List.mem_append] at hi ⊢
  grind only

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {cfg : MConf} {vec : PAddr} {F K : IProp GF} {img : Image} {s : State}

theorem valid (session : Console.Log.Session cpu cfg K vec F img)
    (code : ImageOK img) (h : Drain.Returned img s) (seed : Cache.Seed img s.mem) :
    windows img Console.program.rows ∗ sConf cpu (DFrac.own 1) cfg ∗ clockCells cpu ∗
      pcIs cpu Take.returnPC ∗ K ∗ s.own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt K cpu cfg Cache.Enter.exitPC
        iprop(∃ t : State, ⌜Post img s t⌝ ∗ t.own cpu ∗ Sbi.trap cpu vec ∗ F)
      ⊢ wpLoop cpu := by
  have access := session.access cfg session.cfg
  have ok := session.code.programCode.instructions
  have openLog := Record.enter cpu session.cfg Console.imageWithin access h.ready h.live.custom h.live.serial
    img (Early.codeOK_subset img ok openingRows)
  dsimp only [Record.enterContract,Record.entry] at openLog
  unfold Binary.resumeAt at openLog ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HK,Hs,Htrap,HF,HΦ⟩
  icases Replay.Program.subsetWindows (GF := GF) img openingRows $$ Hw with Hentry
  iapply openLog
  iframe Hentry Hc Hclk Hp HK Hs
  iintro Hc Hclk Hp HK ⟨%t,%start,Ht⟩
  obtain ⟨r,_,log⟩ := show Record.Entered s t from start
  have call := Console.Log.kspace session log (start.framed h.live.stack)
    code.text code.account.text.ending.line (start.ro h.live.ro)
  unfold Binary.resumeAt at call
  iapply call
  iframe Hw Hc Hclk Hp HK Ht Htrap HF
  iintro Hc Hclk Hp HK ⟨%u,%back,Hu,Htrap,HF⟩
  have closeOK := Early.codeOK_subset img ok closingRows
  rw [codeOK_append,Bool.and_eq_true] at closeOK
  icases Replay.Program.subsetWindows (GF := GF) img closingRows $$ Hw with Hout
  icases windows_append img _ _ $$ Hout with ⟨Hrelease,Hnext⟩
  have release := Record.resume cpu session.cfg Console.imageWithin access start back.toReturned img closeOK.1
  dsimp only [Record.resumeContract,Metadata.Borrow.Segment.contract] at release
  rw [show Console.Unlock.entry = Console.loggedPC from rfl] at release
  unfold Binary.resumeAt at release
  iapply release
  iframe Hrelease Hc Hclk Hp HK Hu
  iintro Hc Hclk Hp HK ⟨%v,%done,Hv⟩
  have ready : Next.Ready v img := ⟨done.sp,done.space,done.ro h.live.ro,code.table⟩
  have restOK := closeOK.2
  rw [codeOK_append,Bool.and_eq_true] at restOK
  icases windows_append img _ _ $$ Hnext with ⟨Htable,Hcache⟩
  have invoke := Next.valid cpu session.cfg Console.imageWithin access ready img restOK.1
  dsimp only [Next.contract,Next.entry] at invoke
  unfold Binary.resumeAt at invoke
  iapply invoke
  iframe Htable Hc Hclk Hp HK Hv
  iintro Hc Hclk Hp HK ⟨%z,%post,Hz⟩
  have mem := (seed.logged done).located post
  have localCache : Cache.Enter.Ready z := ⟨post.primary (done.gp.trans h.gp),post.size,
    mem.borrow code.initial,mem.count code.initial⟩
  have refill := Cache.Enter.valid cpu session.cfg Console.imageWithin access localCache img restOK.2
  dsimp only [Cache.Enter.contract,Metadata.Borrow.Segment.contract,Cache.Enter.entry] at refill
  rw [← Cache.Enter.rows.eq_def] at refill
  unfold Binary.resumeAt at refill
  iapply refill
  iframe Hcache Hc Hclk Hp HK Hz
  iintro Hc Hclk Hp HK ⟨%a,%entered,Ha⟩
  iapply HΦ $$ Hc Hclk Hp HK
  iexists a
  iframe Ha Htrap HF
  ipureintro
  exact ⟨h,v,z,done,post,localCache,entered⟩

end M0.Runtime.Kspace
