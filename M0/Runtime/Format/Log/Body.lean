import M0.Runtime.Format.Log.Spec
import M0.Runtime.PadIntegral.Link

/-! Print the literal body, follow its long tag and prepare the
digit buffer for the first endpoint of an arbitrary interval. -/
namespace M0.Runtime.Format.Console.Log
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped
open Node (frame)

set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {vec : PAddr} {F K : IProp GF} {img : Image}
    {r u : RegMap} {xs ys : Bytes} {m : Memory} {d : LogSite} {base limit w v : PAddr}

private theorem digits (h : Session cpu c K vec F img) (d : LogSite) (base : PAddr)
    (r : RegMap) (v : PAddr) (st : Bytes) (ro : ReadOnly img (Node.Cpus.memory xs m)) :
    Binary.path phys K cpu c digitsPC ((frame (startDigits d base r v) (digitsStack st d) m).own cpu)
      (Early.code hexCode.sites) hexLayout.pad
      (iprop(∃ q ds, ⌜LowerHex.Output hexLayout (startAt d).buffer (startDigits d base r v)
        base q ds⌝ ∗ (frame q ((startAt d).digits (rangeStack st d) ds) m).own cpu) : IProp GF) :=
  LowerHex.validWith (b := (startAt d).buffer) cpu h.cfg imageWithin (h.access _ h.cfg) hexLinked
    (hexValidAt (startValidAt d).buf h.code.digits ro) ⟨rfl,rfl,rfl⟩ (digitsStack st d)

theorem body (h : Session cpu c K vec F img) (text : Body img d) (flags : FlagBytes img d)
    (pair : read xs (payloadOff d) 8 = messageAt d ∧ read xs (payloadOff d+8) 8 = d.array)
    (range : RangeArg d (Node.Cpus.memory xs m))
    (start : Report.Word (Node.Cpus.memory xs m) (physical (rangeAddr d)) 8 base)
    (ro : ReadOnly img (Node.Cpus.memory (childStack r w xs d) m)) :
    windows img program.rows ∗ sConf cpu (DFrac.own 1) c ∗ clockCells cpu ∗ pcIs cpu KA.fmtWrite ∗ K ∗
      (frame (childRegs r w xs d) (childStack r w xs d) m).own cpu ∗ Sbi.trap cpu vec ∗ F ∗
      (∀ v q ds, ⌜LowerHex.Output hexLayout (startAt d).buffer
        (startDigits d base (childRegs r w xs d) v) base q ds⌝ -∗
        Binary.resumeAt K cpu c hexLayout.pad
          iprop((frame q ((startAt d).digits (rangeStack (childBytes r w xs d) d) ds) m).own cpu ∗
            Sbi.trap cpu vec ∗ F)) ⊢ wpLoop cpu := by
  have pad := digits (m := m) (xs := childBytes r w xs d) h d base (childRegs r w xs d)
  obtain ⟨access,svc,direct,cfg,ready,same,code⟩ := h
  have live : ReadOnly img (Node.Cpus.memory (childBytes r w xs d) m) := ReadOnly.newStack ro _
  have enter := run_pathWith imageWithin cpu _ cfg (access _ cfg) _ _ _ _ _
    (innerRun r w code.data text pair ro) img code.checked.2.2.2.1
  have loop := writeSliceWith access svc direct imageWithin code.loopOK cfg ready
    (innerLive (childRegs r w xs d) d) (text.tail live)
  rw [same] at loop
  unfold Binary.resumeAt at enter loop ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,Hs,Htrap,HF,HΦ⟩
  icases Input.hexWindows (GF := GF) img $$ Hw with Hhex
  icases Input.rangeWindows (GF := GF) img $$ Hw with Hrange
  icases Input.innerWindows (GF := GF) img $$ Hw with Hinner
  icases Input.loopWindows (GF := GF) img $$ Hw with Hloop
  iapply enter
  iframe Hinner Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT Hregs
  iapply loop
  iframe Hloop Hc Hclk Hp HT Hregs Htrap HF
  iintro %v Hc Hclk Hp HT ⟨Hout,Htrap,HF⟩
  have select := run_pathWith imageWithin cpu _ cfg (access _ cfg) _ _ _ _ _
    (toDigitsAt r w v flags range start live) img code.checked.2.2.2.2.1
  unfold Binary.resumeAt returned at select
  iapply select
  iframe Hrange Hc Hclk Hp HT Hout
  iintro Hc Hclk Hp HT Hdigits
  have last := pad v (childBytes r w xs d) live img code.checked.2.2.2.2.2.1
  unfold Binary.resumeAt at last
  iapply last
  iframe Hhex Hc Hclk Hp HT Hdigits
  iintro Hc Hclk Hp HT ⟨%q,%ds,%out,Hpad⟩
  iapply HΦ $$ %v %q %ds %out Hc Hclk Hp HT
  iframe Hpad Htrap HF

end M0.Runtime.Format.Console.Log
