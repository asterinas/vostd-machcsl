import M0.Runtime.Kspace.Proof
import M0.Runtime.Kspace.Record.Link
import M0.Runtime.Kspace.Next.Link
import M0.Runtime.Kspace.Cache.Enter.Link
import M0.Runtime.Kspace.Cache.Preserve
import M0.Runtime.Kspace.Pool.Link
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

theorem closingRows : Early.code Console.Unlock.sites ++
    (Next.rows ++ (Cache.Enter.rows ++ Pool.rows)) ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro i hi
  simp only [Console.reservedCode,Console.kspaceCode,List.mem_append] at hi ⊢
  grind only

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {cfg : MConf} {vec : PAddr} {F K : IProp GF} {img : Image} {s : State}

theorem valid {counter : PAddr} (session : Console.Log.Session cpu cfg K vec F img)
    (code : ImageOK img) (h : Drain.Returned img s) (seed : Cache.Seed img s.mem counter) :
    windows img Console.program.rows ∗ sConf cpu (DFrac.own 1) cfg ∗ clockCells cpu ∗
      pcIs cpu Take.returnPC ∗ K ∗ s.own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt K cpu cfg Pool.exitPC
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
  have fetch := restOK.2
  rw [codeOK_append,Bool.and_eq_true] at fetch
  icases windows_append img _ _ $$ Hcache with ⟨Hmiss,Hpool⟩
  have refill := Cache.Enter.valid cpu session.cfg Console.imageWithin access localCache img fetch.1
  dsimp only [Cache.Enter.contract,Metadata.Borrow.Segment.contract,Cache.Enter.entry] at refill
  rw [← Cache.Enter.rows.eq_def] at refill
  unfold Binary.resumeAt at refill
  iapply refill
  iframe Hmiss Hc Hclk Hp HK Hz
  iintro Hc Hclk Hp HK ⟨%a,%entered,Ha⟩
  have empty : Pool.Miss.Empty a.mem := by
    intro i lo hi
    have clean := mem.empty code.initial i lo hi
    refine entered.writes.keep clean ?_
    have sep : ∀ j : Fin 15, apart Cache.Enter.borrowPA 8 (Pool.Miss.countPA (3 + j.val)) 8 :=
      by decide +kernel
    obtain ⟨j,rfl⟩ : ∃ j : Fin 15, i = 3 + j.val := ⟨⟨i - 3,by omega⟩,by simp; omega⟩
    exact sep j
  have startPool : Pool.Ready a :=
    ⟨⟨entered.sp.trans post.sp,entered.gp.trans ((post.keeps 3 (by decide)).trans (done.gp.trans h.gp)),
      (post.framed (done.framed h.live.stack)).keep entered.writes.toShape⟩,
     entered.alignment,entered.bytes,entered.writes.keep (mem.pool code.initial) (by decide +kernel),empty⟩
  have alloc := Pool.valid cpu session.cfg Console.imageWithin access startPool img fetch.2
  dsimp only [Pool.contract,Metadata.Borrow.Segment.contract] at alloc
  rw [← Pool.rows.eq_def,show Pool.entry = Cache.Enter.exitPC from rfl] at alloc
  unfold Binary.resumeAt at alloc
  iapply alloc
  iframe Hpool Hc Hclk Hp HK Ha
  iintro Hc Hclk Hp HK ⟨%t,%miss,Ht⟩
  iapply HΦ $$ Hc Hclk Hp HK
  iexists t
  iframe Ht Htrap HF
  ipureintro
  exact ⟨h,v,z,a,done,post,localCache,entered,miss⟩

end M0.Runtime.Kspace
