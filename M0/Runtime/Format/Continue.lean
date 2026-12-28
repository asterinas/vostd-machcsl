import M0.Runtime.Format.Return

/-! After INFO, write the two-byte separator, dispatch the empty string
and call the nested formatter. All transitions use the post-ECALL
configuration. Keep the exact caller state and stack as witnesses. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Node (frame)

set_option maxHeartbeats 7200000
set_option maxRecDepth 65536

variable [platform : Board] [Reset.StubWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def nestedPoint (img : Image) (n : Nat) : Checkpoint GF where
  pc := KA.fmtWrite
  state f real rest := iprop%
    ∃ r xs m w, ⌜program.run i.config.ram KA.nodeFind (i.tailStart k img f) n =
      some (KA.fmtWrite,frame r xs m) ∧
      toWriter.run i.config.ram KA.nodeFind (i.tailStart k img f) (n+2) =
      some (requestPC,frame (request r) (buffer r xs) m) ∧ Report i.config (frame r xs m) ∧
      ReadOnly img (Node.Cpus.memory (Console.childStack r w xs) m)⌝ ∗
      (frame (Console.childRegs r w xs) (Console.childStack r w xs) m).own (i.hart k) ∗
      real.pool (i.tailPool.takeRows Console.program.rows).free ∗
      windows img Console.program.rows ∗ i.tailFrame k img f rest

variable {img : Image} {n : Nat}

theorem toNested (code : Console.Linked img) (n : Nat)
    (real : BootImage) (extra : IProp GF) :
    let cpu := i.hart k
    let f := i.handoffFile k
    let rest := iprop(Sbi.fallbackAt Reset.vector ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    resumeAt cpu c KA.fmtWrite ((i.nestedPoint k img n).state f real rest) ⊢
    resumeAt cpu c Console.returnPC ((i.infoPoint k img n).state f real rest) := by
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
  dsimp only [infoPoint,nestedPoint]
  unfold resumeAt tailFrame
  iintro HΦ Hc Hclk Hp HT ⟨%r, %xs, %m, %v, %facts, Hs, Hpool, #Hw, Hbase, Hchosen, Hfind,
    Hcells, Hroot, Htrap, HF, Hextra⟩
  obtain ⟨initial,run,report,ro⟩ := facts
  have enter := run_pathIn Console.imageWithin cpu _ cfg _ _ _ _ _
    (Console.shortRun r v code.separator ro) img code.checked.2.1
  have loop := WriteStr.nonempty (r := Console.short r v) (img := img)
    (m := Node.Cpus.memory (buffer r xs) m) (bank := Allocation.imageBank)
    (p := formatString+2) (n := 2) (dest := Console.literalPC) (stop := formatString+4)
    svc (show BitVec.extractLsb' 0 2 (f .mtvec) = 0#2 by
      change BitVec.extractLsb' 0 2 Reset.vector = 0#2
      decide +kernel) Console.imageWithin code.checked.1 cfg ready
    (Console.separatorArgs r v code.separator ro) (by kernel_rfl) (by kernel_rfl)
    (by kernel_rfl) (by
      unfold WriteStr.target
      rw [show (Console.short r v).get 1 = Console.literalPC by kernel_rfl]
      kernel_rfl)
  have stack (s : RegMap) :
      Early.State.mk s (Node.Cpus.memory (buffer r xs) m) = frame s (buffer r xs) m := rfl
  simp only [stack,← Console.writerCode.eq_def,← Console.colonRequest.eq_def] at loop
  icases literalWindows (GF := GF) img $$ Hw with Hliteral
  icases writerWindows (GF := GF) img $$ Hw with Hloop
  icases nextWindows (GF := GF) img $$ Hw with Hnext
  unfold resumeAt at enter loop
  unfold Console.afterLevel at enter
  iapply enter
  iframe Hliteral Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT Hregs
  rw [show Sbi.post (Sbi.post (afterService f) requestPC) requestPC =
      Sbi.post (afterService f) requestPC by rfl] at loop
  iapply loop
  iframe Hloop Hc Hclk Hp HT Hregs Htrap HF
  iintro %w Hc Hclk Hp HT ⟨Hout,Htrap,HF⟩
  have finish := run_pathIn Console.imageWithin cpu _ cfg _ _ _ _ _
    (Console.nextRun r w code.data code.tags report.stack ro) img code.checked.2.2.1
  unfold resumeAt at finish
  rw [← Console.dropValue r v w] at finish
  iapply finish
  iframe Hnext Hc Hclk Hp HT Hout
  iintro Hc Hclk Hp HT Hchild
  iapply HΦ $$ Hc Hclk Hp HT
  iexists r, xs, m, w
  isplit
  · ipureintro
    exact ⟨initial,run,report,ReadOnly.newStack ro _⟩
  iframe Hchild Hpool Hw Hbase Hchosen Hfind Hcells Hroot Htrap HF Hextra

theorem resumeNested (code : Console.Linked img)
    {real : BootImage} {σ : MState} {start : RegFile}
    (prev : i.infoPrefix (GF := GF) k img n real σ start) :
    i.logPrefix k (i.nestedPoint (GF := GF) k img n) real σ start := by
  have cont := i.toNested k code n real (unusedRegs (GF := GF) (i.hart k) start)
  unfold infoPrefix logPrefix at prev
  unfold logPrefix
  dsimp only [infoPoint,nestedPoint] at prev cont ⊢
  iintro ⟨Hm,Hr,HT,HΦ⟩
  iapply prev
  iframe Hm Hr HT
  iapply cont $$ HΦ

def nestedSupervisor (img : Image) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (σ : MState),
    let real := i.initial img (Reset.reference.overlay firmware)
    bootFacts real σ → i.logPrefix k (i.nestedPoint (GF := GF) k img n) real σ (i.handoffFile k)

def nestedReset (img : Image) (a : Reset.Args) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    bootShape real g state ∧
      i.logPrefix k (i.nestedPoint (GF := GF) k img n) real state.m (state.m.regs (i.hart k))

theorem supervisorNested (code : Console.Linked img)
    (prev : i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.infoSupervisor (GF := GF) k img)) :
    i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.nestedSupervisor (GF := GF) k img) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f σ facts => i.resumeNested k code (finish f σ facts)⟩

theorem bootNested (code : Console.Linked img) (a : Reset.Args)
    (prev : i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.infoReset (GF := GF) k img a)) :
    i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.nestedReset (GF := GF) k img a) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f g => ⟨(finish f g).1,i.resumeNested k code (finish f g).2⟩⟩

end M0.Runtime.Input
