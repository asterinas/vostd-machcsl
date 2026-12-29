import M0.Runtime.Format.Service

/-! Run every iteration in MachCSL, including the supervisor trap,
firmware service and machine return. The result ignores the error code,
as the linked OSTD writer does. -/
namespace M0.Runtime.WriteStr
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Early M0.Mapped M0.Sbi
open M0.Runtime.Format.Console

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cpu : CPU} {vec : Addr} {F : IProp GF}
    {img : Image} {r : RegMap} {c : MConf} {m : Memory} {bank : RamBank} {l : Layout}
    {dest pos limit : PAddr} {byte : BitVec 8} {xs : List (BitVec 8)}

omit [Board] [BootWindow] [MachGS hlc GF] [CurCtx] in
theorem sent_next (r : RegMap) (p q e v w : PAddr) (x : BitVec 8) :
    sent ((updated r p e v).set 10 (BitVec.setWidth 64 x)) q w = sent r q w := by
  funext i
  simp only [updated,Sbi.resultRegs,sent,RegMap.set]
  grind

theorem writeSlice {K : IProp GF} (access : ∀ c, Config (GF := GF) c → Access cpu c K)
    (impl : Blocks l) (hs : Service cpu vec F) (hd : BitVec.extractLsb' 0 2 vec = 0#2)
    (sub : bank.Within machine.ram)
    (hw : codeOK img l.loop = true) (hc : Config (GF := GF) c) (hr : Ready c)
    (live : Format.Console.Live dest r pos limit byte)
    (text : readable bank m limit (pos+1) xs) :
    windows img l.loop ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu l.request ∗
      K ∗ (Early.State.mk r m).own cpu ∗ trap cpu vec ∗ F ∗
      (∀ v, Binary.resumeAt K cpu (post c l.request) dest
        iprop((Early.State.mk (sent r limit v) m).own cpu ∗ trap cpu vec ∗ F)) ⊢ wpLoop cpu := by
  have hf : fetchOK l.request := impl.fetch
  have ok := hw
  rw [Layout.loop,codeOK_append,Bool.and_eq_true,codeOK_append,Bool.and_eq_true] at ok
  have first := windows_append (GF := GF) img l.service
    (Early.code l.more ++ Early.code l.last)
  have other := windows_append (GF := GF) img (Early.code l.more) (Early.code l.last)
  unfold Layout.loop
  unfold Layout.service at first ⊢
  induction xs generalizing c r pos byte <;>
    (have small : (r.get 10).toNat < 256 := by rw [live.data]; simp; omega
     have one := byteCall hs hd hf hc (access _ hc) hr live.extension live.selector small ok.1
     have after := post_config hc hr l.request
     unfold State.own
     dsimp only
     iintro ⟨#Hw, Hc, Hclk, Hp, HT, ⟨Hr, Hmem⟩, Htrap, HF, HΦ⟩
     icases first $$ Hw with ⟨Hsvc, Hrows⟩
     icases other $$ Hrows with ⟨Hmore, Hdone⟩
     iapply one
     iframe Hsvc Hc Hclk Hp HT Hr Htrap HF
     unfold Binary.resumeAt
     iintro %err %val Hc Hclk Hp HT ⟨Hr, Htrap, HF⟩)
  · have path := run_pathWith sub cpu _ after (access _ after) _ _ _ _ _ (impl.last err val m bank live text) img ok.2.2
    unfold State.own Binary.resumeAt at path
    dsimp only at path
    iapply path
    iframe Hdone Hc Hclk Hp HT Hr Hmem
    iintro Hc Hclk Hp HT Hregs
    iapply HΦ $$ %val Hc Hclk Hp HT
    iframe Hregs Htrap HF
  · rename_i x xs ih
    obtain ⟨ne,legalByte,word,tail⟩ := text
    obtain ⟨run,live'⟩ := impl.more err val live ne legalByte word
    have path := run_pathWith sub cpu _ after (access _ after) _ _ _ _ _ run img ok.2.1
    unfold State.own Binary.resumeAt at path
    dsimp only at path
    iapply path
    iframe Hmore Hc Hclk Hp HT Hr Hmem
    iintro Hc Hclk Hp HT Hregs
    have again := ih after (hr.postReady l.request) live' tail
    unfold State.own Binary.resumeAt at again
    dsimp only at again
    iapply again
    iframe Hw Hc Hclk Hp HT Hregs Htrap HF
    iintro %w
    rw [sent_next,show post (post c l.request) l.request = post c l.request by rfl]
    iintro Hc Hclk Hp HT Hout
    iapply HΦ $$ %w Hc Hclk Hp HT Hout



omit [Board] [BootWindow] [MachGS hlc GF] [CurCtx] in
theorem requestLive (r : RegMap) (x : BitVec 8) :
    Format.Console.Live (target r) (request r x) (r.get 11) (WriteStr.limit r) x := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  rw [withWord_eq,BitVec.add_zero]; rfl

theorem valid {K : IProp GF} (access : ∀ c, Config (GF := GF) c → Access cpu c K)
    (impl : Blocks l) (hs : Service cpu vec F) (hd : BitVec.extractLsb' 0 2 vec = 0#2)
    (sub : bank.Within machine.ram) (hw : codeOK img (l.rows xs) = true)
    (hc : Config (GF := GF) c) (hr : Ready c) (args : Args bank m r xs) :
    Contract l cpu c vec F img r m xs K := by
  unfold Contract
  cases xs with
  | nil =>
    have empty : r.get 12 = 0 := BitVec.eq_of_toNat_eq args.size
    have path := run_pathWith sub cpu _ hc (access _ hc) _ _ _ _ _ (impl.empty m bank empty) img hw
    dsimp only [Layout.rows,after,result]
    unfold Binary.resumeAt at path ⊢
    iintro ⟨Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
    iapply path
    iframe Hw Hc Hclk Hp HT Hs
    iintro Hc Hclk Hp HT Hout
    iapply HΦ $$ %0 Hc Hclk Hp HT
    iframe Hout Htrap HF
  | cons x tail =>
    have nonzero : r.get 12 ≠ 0 := by
      intro z
      have size := args.size
      rw [z] at size
      simp at size
    obtain ⟨_,ok,word,rest⟩ := args.text
    rw [Layout.rows,codeOK_append,Bool.and_eq_true] at hw
    have path := run_pathWith sub cpu _ hc (access _ hc) _ _ _ _ _ (impl.start nonzero ok word) img hw.1
    have loop := writeSlice access impl hs hd sub hw.2 hc hr (requestLive r x) rest
    dsimp only [Layout.rows,after,result]
    unfold Binary.resumeAt at path loop ⊢
    iintro ⟨Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
    icases windows_append img (Early.code l.start) l.loop $$ Hw with ⟨Hfirst,Hrest⟩
    iapply path
    iframe Hfirst Hc Hclk Hp HT Hs
    iintro Hc Hclk Hp HT Hout
    iapply loop
    iframe Hrest Hc Hclk Hp HT Hout Htrap HF HΦ

end M0.Runtime.WriteStr
