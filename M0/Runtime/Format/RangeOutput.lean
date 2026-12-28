import M0.Runtime.Format.RangeEnd
import M0.Runtime.PadIntegral.Writer

/-! Reuse LowerHex.valid and Endpoint.emit for the exclusive limit.
The only new input load is the upper endpoint of the tracked range. -/
namespace M0.Runtime.Format.Console
open MachCSL M0.Early M0.Mapped Iris Iris.BI Iris.ProofMode
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 3800000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {vec : PAddr} {F : IProp GF} {img : Image} {m : Memory}
    {st xs : Bytes} {b : BootConfig} {u : RegMap}

private theorem limitDigits (cpu : CPU) (cfg : Config (GF := GF) c)
    (code : Linked img) (ro : ReadOnly img (Node.Cpus.memory st m)) (b : BootConfig) (u : RegMap) :
    path cpu c digitsPC ((frame (endDigits b u) (endFrame.saved st) m).own cpu)
      (Early.code hexCode.sites) hexLayout.pad
      (iprop(∃ q ds, ⌜LowerHex.Output hexLayout endFrame.buffer (endDigits b u) b.limit q ds⌝ ∗
        (frame q (endFrame.digits st ds) m).own cpu) : IProp GF) :=
  LowerHex.valid (b := endFrame.buffer) cpu cfg imageWithin hexLinked
    (hexValidAt endValid.buf code.digits ro) ⟨rfl,rfl,rfl⟩ (endFrame.saved st)

theorem writeLimit (svc : Sbi.Service cpu vec F) (direct : BitVec.extractLsb' 0 2 vec = 0#2)
    (cfg : Config (GF := GF) c) (ready : Sbi.Ready c) (code : Linked img)
    (ro : ReadOnly img (Node.Cpus.memory st m)) (caller : RangeCaller u) (saved : RangeSaved st)
    (stack : Report.Stack b (Node.Cpus.memory xs m)) (hi : ∀ j, 0x3d80 ≤ j → st j = xs j) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗
      pcIs cpu dotsReturn ∗ T cpu ∗ (frame u st m).own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      (∀ q ds v, ⌜LowerHex.Output hexLayout endFrame.buffer (endDigits b u) b.limit q ds⌝ -∗
        resumeAt cpu (Sbi.post c requestPC) endFrame.ret
          iprop((frame (endFrame.returned q ds v) (endFrame.output q st ds) m).own cpu ∗
            Sbi.trap cpu vec ∗ F)) ⊢ wpLoop cpu := by
  have select := run_pathIn imageWithin cpu _ cfg _ _ _ _ _
    (endRun (m := m) caller saved) img code.integralParts.2.2.2
  have first := run_pathIn imageWithin cpu _ cfg _ _ _ _ _ (limitRun u stack hi)
  have load := Replay.Program.embed (ys := Early.code rangePath) first (by
    intro s hs
    have sub : hexEntry ⊆ rangePath := by
      intro i h
      simp only [rangePath,List.mem_append,h,or_true]
    exact List.map_subset (fun i : Site => (i.pc,i.row)) sub hs) img code.checked.2.2.2.2.1
  have digits := limitDigits cpu cfg code ro b u img code.checked.2.2.2.2.2.1
  unfold resumeAt at select load digits
  unfold resumeAt
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
  icases integralWindows (GF := GF) img toRangeEnd
    (fun _ h => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h))) $$
      Hw with Hselect
  icases Input.rangeWindows (GF := GF) img $$ Hw with Hentry
  icases Input.hexWindows (GF := GF) img $$ Hw with Hdigits
  iapply select
  iframe Hselect Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT Hs
  iapply load
  iframe Hentry Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT Hs
  iapply digits
  iframe Hdigits Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT ⟨%q,%ds,%out,Hq⟩
  have write := Endpoint.emit svc direct cfg ready code ro endValid
    (st := st) ⟨rfl,rfl,saved.toLiveFields⟩ out
  unfold resumeAt at write
  iapply write
  iframe Hw Hc Hclk Hp HT Hq Htrap HF
  iintro %v Hc Hclk Hp HT Hs
  iapply HΦ $$ %q %ds %v %out Hc Hclk Hp HT Hs

end M0.Runtime.Format.Console
