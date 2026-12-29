import M0.Runtime.Format.WriteRange

/-! Continue the live boot hart through both hexadecimal endpoints,
the separator and the range callback's return to the nested formatter. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Node (frame)

set_option maxHeartbeats 7200000
set_option maxRecDepth 65536

variable [platform : Board] [BootWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

variable {img : Image} {n : Nat}

theorem toRange (s : i.Firmware k GF) (code : Console.Linked img) (dots : Console.Dots img)
    (real : BootImage) (extra : IProp GF) :
    let cpu := i.hart k
    let f := s.regs
    let rest := iprop(s.resource ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    resumeAt cpu c (rv_pc% KA.fmtWrite [124]) ((i.rangePoint k img n).state f real rest) ⊢
    resumeAt cpu c Console.hexLayout.pad ((i.messagePoint k img n).state f real rest) := by
  obtain ⟨access,svc,direct,cfg,ready,same,_⟩ := i.logSession k s code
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

end M0.Runtime.Input
