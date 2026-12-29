import M0.Runtime.Format.WriteRange

/-! Continue the live boot hart through both hexadecimal endpoints,
the separator and the range callback's return to the nested formatter. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Node (frame)

set_option maxHeartbeats 7200000
set_option maxRecDepth 65536

variable [platform : Board] [Reset.StubWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

variable {img : Image} {n : Nat}

theorem toRange (code : Console.Linked img) (dots : Console.Dots img)
    (real : BootImage) (extra : IProp GF) :
    let cpu := i.hart k
    let f := i.handoffFile k
    let rest := iprop(Sbi.fallbackAt Reset.vector ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    resumeAt cpu c (KA.fmtWrite+0x15a) ((i.rangePoint k img n).state f real rest) ⊢
    resumeAt cpu c Console.hexLayout.pad ((i.messagePoint k img n).state f real rest) := by
  obtain ⟨access,svc,direct,cfg,ready,same,_⟩ := i.logSession (GF := GF) k code
  dsimp only [messagePoint,rangePoint]
  unfold resumeAt tailFrame
  iintro HΦ Hc Hclk Hp HT ⟨%r,%xs,%m,%w,%v,%q,%ds,%facts,Hs,Hpool,#Hw,Hbase,Hchosen,Hfind,
    Hcells,Hroot,Htrap,HF,Hextra⟩
  obtain ⟨initial,out,ro⟩ := facts
  have write := Console.writeRange (d := .metadata) access
    svc direct cfg ready same code dots
    (show Console.First .metadata (FrameMeta.trackedStart i.config) r w v xs q ds from out)
    initial.post.report.stack.2.1 ro
  have eq : (Console.startAt .metadata).digits (Console.rangeStack (Console.childBytes r w xs)) ds =
      LowerHex.deposit (Console.digitsStack (Console.childBytes r w xs)) Console.hexBuffer.top ds := rfl
  rw [eq] at write
  unfold Binary.resumeAt at write
  iapply write
  iframe Hw Hc Hclk Hp HT Hs Htrap HF
  iintro Hc Hclk Hp HT ⟨%u,%ys,%result,Hout,Htrap,HF⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists r, xs, m, w, u, ys
  isplit
  · ipureintro
    exact ⟨initial,result,ReadOnly.newStack ro _⟩
  iframe Hout Hpool Hw Hbase Hchosen Hfind Hcells Hroot Htrap HF Hextra

theorem resumeRange (code : Console.Linked img) (dots : Console.Dots img)
    {real : BootImage} {σ : MState} {start : RegFile}
    (prev : i.logPrefix (GF := GF) k (i.messagePoint k img n) real σ start) :
    i.logPrefix (GF := GF) k (i.rangePoint k img n) real σ start := by
  have cont := i.toRange k (n := n) code dots real (unusedRegs (GF := GF) (i.hart k) start)
  unfold logPrefix at prev ⊢
  dsimp only [rangePoint,messagePoint] at prev cont ⊢
  iintro ⟨Hm,Hr,HT,HΦ⟩
  iapply prev
  iframe Hm Hr HT
  iapply cont $$ HΦ

theorem supervisorRange (code : Console.Linked img) (dots : Console.Dots img)
    (prev : i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.messageSupervisor (GF := GF) k img)) :
    i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.rangeSupervisor (GF := GF) k img) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f σ facts => i.resumeRange k code dots (finish f σ facts)⟩

theorem bootRange (code : Console.Linked img) (dots : Console.Dots img) (a : Reset.Args)
    (prev : i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.messageReset (GF := GF) k img a)) :
    i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.rangeReset (GF := GF) k img a) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f g => ⟨(finish f g).1,i.resumeRange k code dots (finish f g).2⟩⟩

end M0.Runtime.Input
