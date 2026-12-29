import M0.Code.Advance
import M0.Runtime.Format.RangeResult

/-! Return from both lower-hex calls with the two actual digit strings
and an unchanged caller stack. This applies to either logger frame. -/
namespace M0.Runtime.Format.Console
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped
open Node (frame)

set_option maxHeartbeats 7200000
set_option maxRecDepth 65536

theorem writeRange [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cpu : CPU} {c : MConf} {vec : PAddr} {F K : IProp GF}
    {img : Image} {d : LogSite} {base limit : PAddr} {m : Memory}
    {r q : RegMap} {w v : PAddr} {xs : Bytes} {ds : List LowerHex.Byte}
    (access : ∀ conf, Config (GF := GF) conf → Mapped.Access cpu conf K)
    (svc : Sbi.Service cpu vec F) (direct : BitVec.extractLsb' 0 2 vec = 0#2)
    (cfg : Config (GF := GF) c) (ready : Sbi.Ready c) (same : Sbi.post c requestPC = c)
    (code : Linked img) (dots : Dots img)
    (out : First d base r w v xs q ds)
    (limitWord : Report.Word (Node.Cpus.memory xs m) (physical (rangeAddr d+8)) 8 limit)
    (ro : ReadOnly img (Node.Cpus.memory ((startAt d).digits (rangeStack (childBytes r w xs d) d) ds) m)) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗
      pcIs cpu hexLayout.pad ∗ K ∗
      (frame q ((startAt d).digits (rangeStack (childBytes r w xs d) d) ds) m).own cpu ∗
      Sbi.trap cpu vec ∗ F ∗
      Binary.resumeAt K cpu c (rv_pc% KA.fmtWrite [124])
        (iprop(∃ u ys, ⌜RangeResultAt d base limit r (childBytes r w xs d) u ys⌝ ∗
          (frame u ys m).own cpu ∗ Sbi.trap cpu vec ∗ F)) ⊢ wpLoop cpu := by
  unfold Binary.resumeAt
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
  let st := childBytes r w xs d
  let written := (startAt d).output q (rangeStack st d) ds
  have first := Endpoint.emitWith access svc direct cfg ready code ro (startValidAt d)
    (startReady d base (childRegs r w xs d) v st) out
  rw [same,show (startAt d).ret = (rv_next% rangePC [19]) by rfl] at first
  unfold Binary.resumeAt at first
  iapply first
  iframe Hw Hc Hclk Hp HT Hs Htrap HF
  iintro %a Hc Hclk Hp HT ⟨Hu,Htrap,HF⟩
  have caller := startCaller out a
  have saved := startSaved out st
  have live : ReadOnly img (Node.Cpus.memory written m) := ReadOnly.newStack ro _
  have enter := run_pathWith imageWithin cpu _ cfg (access _ cfg) _ _ _ _ _
    (dotsRun caller saved.toLiveFields code.data live) img code.integralParts.2.2.1
  have loop := WriteStr.nonemptyWith (r := dotsRegs ((startAt d).returned q ds a))
    (img := img) (m := Node.Cpus.memory written m) (bank := Allocation.imageBank)
    (p := dotsText) (n := 2) (dest := dotsReturn) (stop := dotsText+2)
    access svc direct imageWithin code.checked.1 cfg ready
    (dotsArgs _ dots live) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by
      unfold WriteStr.target
      rw [show (dotsRegs ((startAt d).returned q ds a)).get 1 =
        dotsReturn by kernel_rfl]
      kernel_rfl)
  have frameEq (u : RegMap) :
      Early.State.mk u (Node.Cpus.memory written m) = frame u written m := rfl
  simp only [frameEq,← writerCode.eq_def,← afterDots.eq_def,same] at loop
  icases integralWindows (GF := GF) img toDots
    (fun _ h => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))) $$
      Hw with Henter
  icases Input.writerWindows (GF := GF) img $$ Hw with Hwriter
  unfold Binary.resumeAt at enter loop
  iapply enter
  iframe Henter Hc Hclk Hp HT Hu
  iintro Hc Hclk Hp HT Hv
  iapply loop
  iframe Hwriter Hc Hclk Hp HT Hv Htrap HF
  iintro %z Hc Hclk Hp HT ⟨Hz,Htrap,HF⟩
  have finish := writeLimitAt access svc direct cfg ready code live
    (afterDots_caller caller z) saved limitWord (startAbove out)
  rw [same,show (endAt d).ret = (rv_pc% KA.fmtWrite [124]) by rfl] at finish
  unfold Binary.resumeAt at finish
  iapply finish
  iframe Hw Hc Hclk Hp HT Hz Htrap HF
  iintro %t %hi %y %last Hc Hclk Hp HT ⟨Hout,Htrap,HF⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists (endAt d).returned t hi y, (endAt d).output t written hi
  iframe Hout Htrap HF
  ipureintro
  exact completed out a z y last

end M0.Runtime.Format.Console
