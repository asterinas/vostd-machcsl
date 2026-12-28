import M0.Runtime.Format.Service

/-! Run every iteration in MachCSL, including the supervisor trap,
firmware service and machine return. The result ignores the error code,
as the linked OSTD writer does. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Early M0.Mapped M0.Sbi
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cpu : CPU} {vec : Addr} {F : IProp GF}
    {img : Image} {r : RegMap} {c : MConf} {st : Bytes} {rest : Memory}
    {dest pos limit : PAddr} {byte : BitVec 8} {xs : List (BitVec 8)}

theorem writeSlice (hs : Service cpu vec F) (hd : BitVec.extractLsb' 0 2 vec = 0#2)
    (sub : Allocation.imageBank.Within machine.ram)
    (hw : codeOK img code = true) (hc : Config (GF := GF) c) (hr : Ready c)
    (live : Live dest r pos limit byte)
    (text : readable Allocation.imageBank (Node.Cpus.memory st rest) limit (pos+1) xs) :
    windows img code ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu requestPC ∗
      T cpu ∗ (frame r st rest).own cpu ∗ trap cpu vec ∗ F ∗
      (∀ v, resumeAt cpu (post c requestPC) dest
        iprop((frame (sent r limit v) st rest).own cpu ∗ trap cpu vec ∗ F)) ⊢ wpLoop cpu := by
  have hf : fetchOK requestPC := ⟨BootWindow.ram (by decide +kernel),by decide +kernel⟩
  have ok := hw
  rw [code,codeOK_append,Bool.and_eq_true,codeOK_append,Bool.and_eq_true] at ok
  have first := windows_append (GF := GF) img service
    (Early.code (advance ++ again) ++ Early.code (advance ++ done))
  have other := windows_append (GF := GF) img (Early.code (advance ++ again)) (Early.code (advance ++ done))
  unfold code
  unfold service at first ⊢
  induction xs generalizing c r pos byte <;>
    (have small : (r.get 10).toNat < 256 := by rw [live.data]; simp; omega
     have one := byteCall hs hd hf hc hr live.extension live.selector small ok.1
     have after := post_config hc hr requestPC
     unfold State.own
     dsimp only [Node.frame]
     iintro ⟨#Hw, Hc, Hclk, Hp, HT, ⟨Hr, Hmem⟩, Htrap, HF, HΦ⟩
     icases first $$ Hw with ⟨Hsvc, Hrows⟩
     icases other $$ Hrows with ⟨Hmore, Hdone⟩
     iapply one
     iframe Hsvc Hc Hclk Hp HT Hr Htrap HF
     unfold resumeAt
     iintro %err %val Hc Hclk Hp HT ⟨Hr, Htrap, HF⟩)
  · have path := run_pathIn sub cpu _ after _ _ _ _ _ (lastStep (st := st) (rest := rest)
      live err val text) img ok.2.2
    unfold State.own resumeAt at path
    dsimp only [Node.frame,advancePC] at path
    iapply path
    iframe Hdone Hc Hclk Hp HT Hr Hmem
    iintro Hc Hclk Hp HT Hregs
    iapply HΦ $$ %val Hc Hclk Hp HT
    iframe Hregs Htrap HF
  · rename_i x xs ih
    obtain ⟨ne,legalByte,word,tail⟩ := text
    obtain ⟨run,live'⟩ := loopStep live err val ne legalByte word
    have path := run_pathIn sub cpu _ after _ _ _ _ _ run img ok.2.1
    unfold State.own resumeAt at path
    dsimp only [Node.frame,advancePC] at path
    iapply path
    iframe Hmore Hc Hclk Hp HT Hr Hmem
    iintro Hc Hclk Hp HT Hregs
    have again := ih after (hr.postReady requestPC) live' tail
    unfold State.own resumeAt at again
    dsimp only [Node.frame] at again
    iapply again
    iframe Hw Hc Hclk Hp HT Hregs Htrap HF
    iintro %w
    rw [sent_next,show post (post c requestPC) requestPC = post c requestPC by rfl]
    iintro Hc Hclk Hp HT Hout
    iapply HΦ $$ %w Hc Hclk Hp HT Hout

end M0.Runtime.Format.Console
