import M0.Runtime.Format.Log.Finish
import M0.Runtime.Format.Epilogue.Link

/-! Finish the nested formatting call, issue the final line feed and
return to the logger. The writer may receive any SBI return value. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Node (frame)

set_option maxHeartbeats 7200000
set_option maxRecDepth 65536

variable [platform : Board] [BootWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def loggedPoint (img : Image) (n : Nat) : Checkpoint GF where
  pc := Console.loggedPC
  state f real rest := iprop%
    ∃ r xs m w u ys v, ⌜Origin img i.config (i.tailStart k img f) n r xs m ∧
      Console.RangeResult i.config r (Console.childBytes r w xs) u ys ∧
      ReadOnly img (Node.Cpus.memory ys m) ∧
      Console.Returned r (Console.finalRegs r w xs u v) FrameMeta.logSP ∧
      (Console.finalRegs r w xs u v).get 3 = r.get 3 ∧
      ∀ j, 0x3d80 ≤ j → ys j = xs j⌝ ∗
      (frame (Console.finalRegs r w xs u v) ys m).own (i.hart k) ∗
      real.pool (i.tailPool.takeRows Console.program.rows).free ∗
      windows img Console.program.rows ∗ i.tailFrame k img f rest

variable {img : Image} {n : Nat}

theorem toLogged (s : i.Firmware k GF) (code : Console.Linked img) (data : Console.EndBytes img)
    (real : BootImage) (extra : IProp GF) :
    let cpu := i.hart k
    let f := s.regs
    let rest := iprop(s.resource ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    resumeAt cpu c Console.loggedPC ((i.loggedPoint k img n).state f real rest) ⊢
    resumeAt cpu c (rv_pc% KA.fmtWrite [124]) ((i.rangePoint k img n).state f real rest) := by
  dsimp only [loggedPoint,rangePoint]
  unfold resumeAt tailFrame
  iintro HΦ Hc Hclk Hp HT ⟨%r, %xs, %m, %w, %u, %ys, %facts, Hs, Hpool, #Hw, Hbase, Hchosen,
    Hfind, Hcells, Hroot, Htrap, HF, Hextra⟩
  obtain ⟨initial,h,ro⟩ := facts
  have done := Console.Log.finish (i.logSession k s code) h
    initial.post.report.arguments.1 data ro
  unfold Binary.resumeAt at done
  iapply done
  iframe Hw Hc Hclk Hp HT Hs Htrap HF
  iintro %v %info Hc Hclk Hp HT ⟨Hlogged,Htrap,HF⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists r, xs, m, w, u, ys, v
  isplit
  · ipureintro
    exact ⟨initial,h,ro,info.toReturned,info.gp,info.above⟩
  iframe Hlogged Hpool Hw Hbase Hchosen Hfind Hcells Hroot Htrap HF Hextra

end M0.Runtime.Input
