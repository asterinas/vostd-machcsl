import M0.Runtime.Format.Log.Spec

/-! Emit the separator, return from the empty argument and invoke
the recursive formatter through the checked callback pointer. -/
namespace M0.Runtime.Format.Console.Log
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {vec : PAddr} {F K : IProp GF} {img : Image}
    {r u : RegMap} {xs ys : Bytes} {m : Memory} {d : LogFrame} {base limit w v : PAddr}

theorem separator (h : Session cpu c K vec F img) (v : PAddr)
    (args : LogArgs d (Node.Cpus.memory xs m))
    (ro : ReadOnly img (Node.Cpus.memory (buffer r xs d) m)) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu returnPC ∗ K ∗
      (frame (sent (request r d) (infoText+4) v) (buffer r xs d) m).own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      (∀ w, Binary.resumeAt K cpu c KA.fmtWrite
        iprop((frame (childRegs r w xs d) (childStack r w xs d) m).own cpu ∗ Sbi.trap cpu vec ∗ F))
      ⊢ wpLoop cpu := by
  obtain ⟨access,svc,direct,cfg,ready,same,code⟩ := h
  unfold Binary.resumeAt
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
  have enter := run_pathWith imageWithin cpu _ cfg (access _ cfg) _ _ _ _ _
    (shortRun r v code.separator ro d) img code.checked.2.1
  have loop := WriteStr.nonemptyWith (r := short r v d) (img := img)
    (m := Node.Cpus.memory (buffer r xs d) m) (bank := Allocation.imageBank)
    (p := formatString+2) (n := 2) (dest := literalPC) (stop := formatString+4)
    access svc direct imageWithin code.checked.1 cfg ready
    (separatorArgs r v code.separator ro d) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by
      unfold WriteStr.target
      rw [show (short r v d).get 1 = literalPC by kernel_rfl]
      kernel_rfl)
  have stack (s : RegMap) :
      Early.State.mk s (Node.Cpus.memory (buffer r xs d) m) = frame s (buffer r xs d) m := rfl
  simp only [stack,← writerCode.eq_def,← colonRequest.eq_def] at loop
  icases Input.literalWindows (GF := GF) img $$ Hw with Hliteral
  icases Input.writerWindows (GF := GF) img $$ Hw with Hloop
  icases Input.nextWindows (GF := GF) img $$ Hw with Hnext
  unfold Binary.resumeAt at enter loop
  unfold afterLevel at enter
  iapply enter
  iframe Hliteral Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT Hregs
  rw [same] at loop
  iapply loop
  iframe Hloop Hc Hclk Hp HT Hregs Htrap HF
  iintro %w Hc Hclk Hp HT ⟨Hout,Htrap,HF⟩
  have finish := run_pathWith imageWithin cpu _ cfg (access _ cfg) _ _ _ _ _
    (nextRun d r w code.data code.tags args ro) img code.checked.2.2.1
  unfold Binary.resumeAt at finish
  rw [← dropValue r v w d] at finish
  iapply finish
  iframe Hnext Hc Hclk Hp HT Hout
  iintro Hc Hclk Hp HT Hchild
  iapply HΦ $$ %w Hc Hclk Hp HT
  iframe Hchild Htrap HF

end M0.Runtime.Format.Console.Log
