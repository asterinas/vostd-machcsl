import M0.Runtime.Format.Log.Separator

/-! After INFO, write the two-byte separator, dispatch the empty string
and call the nested formatter. All transitions use the post-ECALL
configuration. Keep the exact caller state and stack as witnesses. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Node (frame)

set_option maxHeartbeats 7200000
set_option maxRecDepth 65536

variable [platform : Board] [BootWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def nestedPoint (img : Image) (n : Nat) : Checkpoint GF where
  pc := KA.fmtWrite
  state f real rest := iprop%
    ∃ r xs m w, ⌜i.writerOrigin k img f n r xs m ∧
      ReadOnly img (Node.Cpus.memory (Console.childStack r w xs) m)⌝ ∗
      (frame (Console.childRegs r w xs) (Console.childStack r w xs) m).own (i.hart k) ∗
      real.pool (i.tailPool.takeRows Console.program.rows).free ∗
      windows img Console.program.rows ∗ i.tailFrame k img f rest

variable {img : Image} {n : Nat}

theorem logSession (s : i.Firmware k GF) (code : Console.Linked img) :
    Console.Log.Session (i.hart k) (Sbi.post (afterService s.regs) requestPC)
      (T (GF := GF) (i.hart k)) (s.regs .mtvec) s.resource img :=
  ⟨fun _ hc => Access.boot _ hc,s.service,s.direct,
    Sbi.post_config (Firmware.config i k s) (s.ready.postReady _) requestPC,
    (s.ready.postReady _).postReady requestPC,rfl,code⟩

theorem toNested (s : i.Firmware k GF) (code : Console.Linked img) (n : Nat)
    (real : BootImage) (extra : IProp GF) :
    let cpu := i.hart k
    let f := s.regs
    let rest := iprop(s.resource ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    resumeAt cpu c KA.fmtWrite ((i.nestedPoint k img n).state f real rest) ⊢
    resumeAt cpu c Console.returnPC ((i.infoPoint k img n).state f real rest) := by
  dsimp only [infoPoint,nestedPoint]
  unfold resumeAt tailFrame
  iintro HΦ Hc Hclk Hp HT ⟨%r, %xs, %m, %v, %facts, Hs, Hpool, #Hw, Hbase, Hchosen, Hfind,
    Hcells, Hroot, Htrap, HF, Hextra⟩
  obtain ⟨initial,ro⟩ := facts
  have sep := Console.Log.separator (r := r) (i.logSession k s code) v
    (Console.LogArgs.report initial.1.post.report.stack) ro
  unfold Binary.resumeAt at sep
  iapply sep
  iframe Hw Hc Hclk Hp HT Hs Htrap HF
  iintro %w Hc Hclk Hp HT ⟨Hchild,Htrap,HF⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists r, xs, m, w
  isplit
  · ipureintro
    exact ⟨initial,ReadOnly.newStack ro _⟩
  iframe Hchild Hpool Hw Hbase Hchosen Hfind Hcells Hroot Htrap HF Hextra

end M0.Runtime.Input
