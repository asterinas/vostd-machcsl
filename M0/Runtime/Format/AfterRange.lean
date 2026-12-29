import M0.Runtime.Format.Log.Finish
import M0.Runtime.Format.Epilogue.Link

/-! Finish the nested formatting call, issue the final line feed and
return to the logger. The writer may receive any SBI return value. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Node (frame)

set_option maxHeartbeats 7200000
set_option maxRecDepth 65536

variable [platform : Board] [Reset.StubWindow] {dt : File} {pa : PAddr} {fw : Nat}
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

theorem toLogged (code : Console.Linked img) (data : Console.EndBytes img)
    (real : BootImage) (extra : IProp GF) :
    let cpu := i.hart k
    let f := i.handoffFile k
    let rest := iprop(Sbi.fallbackAt Reset.vector ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    resumeAt cpu c Console.loggedPC ((i.loggedPoint k img n).state f real rest) ⊢
    resumeAt cpu c (KA.fmtWrite+0x15a) ((i.rangePoint k img n).state f real rest) := by
  dsimp only [loggedPoint,rangePoint]
  unfold resumeAt tailFrame
  iintro HΦ Hc Hclk Hp HT ⟨%r, %xs, %m, %w, %u, %ys, %facts, Hs, Hpool, #Hw, Hbase, Hchosen,
    Hfind, Hcells, Hroot, Htrap, HF, Hextra⟩
  obtain ⟨initial,h,ro⟩ := facts
  have done := Console.Log.finish (i.logSession (GF := GF) k code) h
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

theorem resumeLogged (code : Console.Linked img) (data : Console.EndBytes img)
    {real : BootImage} {σ : MState} {start : RegFile}
    (prev : i.logPrefix k (i.rangePoint (GF := GF) k img n) real σ start) :
    i.logPrefix k (i.loggedPoint (GF := GF) k img n) real σ start := by
  have cont := i.toLogged k (n := n) code data real (unusedRegs (GF := GF) (i.hart k) start)
  unfold logPrefix at prev ⊢
  dsimp only [loggedPoint,rangePoint] at prev cont ⊢
  iintro ⟨Hm,Hr,HT,HΦ⟩
  iapply prev
  iframe Hm Hr HT
  iapply cont $$ HΦ

def loggedSupervisor (img : Image) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (σ : MState),
    let real := i.initial img (Reset.reference.overlay firmware)
    bootFacts real σ → i.logPrefix k (i.loggedPoint (GF := GF) k img n) real σ (i.handoffFile k)

def loggedReset (img : Image) (a : Reset.Args) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    bootShape real g state ∧
      i.logPrefix k (i.loggedPoint (GF := GF) k img n) real state.m (state.m.regs (i.hart k))

theorem supervisorLogged (code : Console.Linked img) (data : Console.EndBytes img)
    (prev : i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.rangeSupervisor (GF := GF) k img)) :
    i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.loggedSupervisor (GF := GF) k img) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f σ facts => i.resumeLogged k code data (finish f σ facts)⟩

theorem bootLogged (code : Console.Linked img) (data : Console.EndBytes img) (a : Reset.Args)
    (prev : i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.rangeReset (GF := GF) k img a)) :
    i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.loggedReset (GF := GF) k img a) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f g => ⟨(finish f g).1,i.resumeLogged k code data (finish f g).2⟩⟩

end M0.Runtime.Input
