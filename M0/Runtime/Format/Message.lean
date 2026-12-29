import M0.Runtime.Format.Log.Body
import M0.Runtime.Format.Continue
import M0.Runtime.LowerHex.Slice
import M0.Memory.FrameMeta.Extrema.Boot

/-! Follow the recursive formatter through its first literal, dispatch
the range formatter and convert this boot configuration's tracked base to lower hex.
The checkpoint exposes the resulting slice at pad_integral entry.
The continuation has the post-service configuration of the boot hart. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Node (frame)

set_option maxHeartbeats 7200000
set_option maxRecDepth 65536

variable [platform : Board] [Reset.StubWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def messagePoint (img : Image) (n : Nat) : Checkpoint GF where
  pc := Console.hexLayout.pad
  state f real rest := iprop%
    ∃ r xs m w v q ds, ⌜Origin img i.config (i.tailStart k img f) n r xs m ∧
      LowerHex.Output Console.hexLayout Console.hexBuffer
        (Console.digitsRegs i.config (Console.childRegs r w xs) v)
        (FrameMeta.trackedStart i.config) q ds ∧
      ReadOnly img (Node.Cpus.memory (LowerHex.deposit
        (Console.digitsStack (Console.childBytes r w xs)) Console.hexBuffer.top ds) m)⌝ ∗
      (frame q (LowerHex.deposit (Console.digitsStack (Console.childBytes r w xs))
        Console.hexBuffer.top ds) m).own (i.hart k) ∗
      real.pool (i.tailPool.takeRows Console.program.rows).free ∗
      windows img Console.program.rows ∗ i.tailFrame k img f rest

variable {img : Image} {n : Nat}

theorem toMessage (code : Console.Linked img)
    (real : BootImage) (extra : IProp GF) :
    let cpu := i.hart k
    let f := i.handoffFile k
    let rest := iprop(Sbi.fallbackAt Reset.vector ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    resumeAt cpu c Console.hexLayout.pad ((i.messagePoint k img n).state f real rest) ⊢
    resumeAt cpu c KA.fmtWrite ((i.nestedPoint k img n).state f real rest) := by
  dsimp only [nestedPoint,messagePoint]
  unfold resumeAt tailFrame
  iintro HΦ Hc Hclk Hp HT ⟨%r, %xs, %m, %w, %facts, Hs, Hpool, #Hw, Hbase, Hchosen, Hfind,
    Hcells, Hroot, Htrap, HF, Hextra⟩
  obtain ⟨⟨initial,_⟩,ro⟩ := facts
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ptr,fn⟩ := initial.post.report.stack
  have run := Console.Log.body (r := r) (w := w) (i.logSession (GF := GF) k code) code.body code.flags
    initial.post.pair ⟨ptr,fn⟩ initial.post.report.stack.1 ro
  have eq (ds : List LowerHex.Byte) :
      (Console.startAt .metadata).digits (Console.rangeStack (Console.childBytes r w xs)) ds =
        LowerHex.deposit (Console.digitsStack (Console.childBytes r w xs)) Console.hexBuffer.top ds := rfl
  simp only [eq,LogSite.frame] at run
  unfold Binary.resumeAt at run
  iapply run
  iframe Hw Hc Hclk Hp HT Hs Htrap HF
  iintro %v %q %ds %out Hc Hclk Hp HT ⟨Hpad,Htrap,HF⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists r, xs, m, w, v, q, ds
  isplit
  · ipureintro
    exact ⟨initial,out,ReadOnly.newStack ro _⟩
  iframe Hpad Hpool Hw Hbase Hchosen Hfind Hcells Hroot Htrap HF Hextra

theorem resumeMessage (code : Console.Linked img)
    {real : BootImage} {σ : MState} {start : RegFile}
    (prev : i.logPrefix k (i.nestedPoint (GF := GF) k img n) real σ start) :
    i.logPrefix k (i.messagePoint (GF := GF) k img n) real σ start := by
  have cont := i.toMessage k (n := n) code real (unusedRegs (GF := GF) (i.hart k) start)
  unfold logPrefix at prev ⊢
  dsimp only [messagePoint,nestedPoint] at prev cont ⊢
  iintro ⟨Hm,Hr,HT,HΦ⟩
  iapply prev
  iframe Hm Hr HT
  iapply cont $$ HΦ

def messageSupervisor (img : Image) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (σ : MState),
    let real := i.initial img (Reset.reference.overlay firmware)
    bootFacts real σ → i.logPrefix k (i.messagePoint (GF := GF) k img n) real σ (i.handoffFile k)

def messageReset (img : Image) (a : Reset.Args) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    bootShape real g state ∧
      i.logPrefix k (i.messagePoint (GF := GF) k img n) real state.m (state.m.regs (i.hart k))

theorem supervisorMessage (code : Console.Linked img)
    (prev : i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.nestedSupervisor (GF := GF) k img)) :
    i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.messageSupervisor (GF := GF) k img) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f σ facts => i.resumeMessage k code (finish f σ facts)⟩

theorem bootMessage (code : Console.Linked img) (a : Reset.Args)
    (prev : i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.nestedReset (GF := GF) k img a)) :
    i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.messageReset (GF := GF) k img a) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f g => ⟨(finish f g).1,i.resumeMessage k code (finish f g).2⟩⟩

end M0.Runtime.Input
