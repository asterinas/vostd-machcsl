import M0.Runtime.Format.RangeResult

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
  let cpu := i.hart k
  let f := i.handoffFile k
  have seed := Reset.witnessAt cpu
  have before : Sbi.Ready (afterService f) := (seed.readyAt _ _).postReady _
  have base : Config (GF := GF) (afterService f) :=
    Sbi.post_config (HandoffAt.enabled (seed.handoffAt _ _)) (seed.readyAt _ _) _
  have cfg := Sbi.post_config base before requestPC
  have ready := before.postReady requestPC
  have svc : Sbi.Service cpu (f .mtvec) (Sbi.fallbackAt (GF := GF) Reset.vector) :=
    Sbi.fallback_service_at cpu Reset.vector (Reset.StubWindow.ram (by decide)) (by decide)
  have direct : BitVec.extractLsb' 0 2 (f .mtvec) = 0#2 := by
    change BitVec.extractLsb' 0 2 Reset.vector = 0#2
    decide +kernel
  have same : Sbi.post (Sbi.post (afterService f) requestPC) requestPC =
      Sbi.post (afterService f) requestPC := rfl
  dsimp only [messagePoint,rangePoint]
  unfold resumeAt tailFrame
  iintro HΦ Hc Hclk Hp HT ⟨%r,%xs,%m,%w,%v,%q,%ds,%facts,Hs,Hpool,#Hw,Hbase,Hchosen,Hfind,
    Hcells,Hroot,Htrap,HF,Hextra⟩
  obtain ⟨initial,report,_,_,out,ro⟩ := facts
  let st := Console.childBytes r w xs
  let written := Console.startFrame.output q (Console.rangeStack st) ds
  have first := Console.Endpoint.emit svc direct cfg ready code ro Console.startValid
    (Console.startReady i.config (Console.childRegs r w xs) v st) out
  have pre : Console.startFrame.digits (Console.rangeStack st) ds =
      LowerHex.deposit (Console.digitsStack (Console.childBytes r w xs)) Console.hexBuffer.top ds := rfl
  rw [same,pre] at first
  unfold resumeAt at first
  iapply first
  iframe Hw Hc Hclk Hp HT Hs Htrap HF
  iintro %a Hc Hclk Hp HT ⟨Hu,Htrap,HF⟩
  have caller := Console.startCaller out a
  have saved := Console.startSaved out st
  have live : ReadOnly img (Node.Cpus.memory written m) := ReadOnly.newStack ro _
  have enter := run_pathIn Console.imageWithin cpu _ cfg _ _ _ _ _
    (Console.dotsRun caller saved.toLiveFields code.data live) img code.integralParts.2.2.1
  have loop := WriteStr.nonempty (r := Console.dotsRegs (Console.startFrame.returned q ds a))
    (img := img) (m := Node.Cpus.memory written m) (bank := Allocation.imageBank)
    (p := Console.dotsText) (n := 2) (dest := Console.dotsReturn) (stop := Console.dotsText+2)
    svc direct Console.imageWithin code.checked.1 cfg ready
    (Console.dotsArgs _ dots live) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by
      unfold WriteStr.target
      rw [show (Console.dotsRegs (Console.startFrame.returned q ds a)).get 1 =
        Console.dotsReturn by kernel_rfl]
      kernel_rfl)
  have frameEq (u : RegMap) :
      Early.State.mk u (Node.Cpus.memory written m) = frame u written m := rfl
  simp only [frameEq,← Console.writerCode.eq_def,← Console.afterDots.eq_def,same] at loop
  icases Console.integralWindows (GF := GF) img Console.toDots
    (fun _ h => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))) $$
      Hw with Henter
  icases writerWindows (GF := GF) img $$ Hw with Hwriter
  unfold resumeAt at enter loop
  iapply enter
  iframe Henter Hc Hclk Hp HT Hu
  iintro Hc Hclk Hp HT Hv
  iapply loop
  iframe Hwriter Hc Hclk Hp HT Hv Htrap HF
  iintro %z Hc Hclk Hp HT ⟨Hz,Htrap,HF⟩
  have finish := Console.writeLimit svc direct cfg ready code live
    (Console.afterDots_caller caller z) saved report.stack (Console.startAbove out)
  rw [same,show Console.endFrame.ret = KA.fmtWrite+0x15a by rfl] at finish
  unfold resumeAt at finish
  iapply finish
  iframe Hw Hc Hclk Hp HT Hz Htrap HF
  iintro %t %hi %y %last Hc Hclk Hp HT ⟨Hout,Htrap,HF⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists r, xs, m, w, Console.endFrame.returned t hi y, Console.endFrame.output t written hi
  isplit
  · ipureintro
    exact ⟨initial,report,Console.completed out a z y last,ReadOnly.newStack live _⟩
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
