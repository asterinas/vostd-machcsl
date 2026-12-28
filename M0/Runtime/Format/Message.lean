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
    ∃ r xs m w v q ds, ⌜program.run i.config.ram KA.nodeFind (i.tailStart k img f) n =
      some (KA.fmtWrite,frame r xs m) ∧ Report i.config (frame r xs m) ∧
      FrameMeta.Extrema.Published (Regions.Normalize.layoutFor i.config) (frame r xs m).mem ∧
      read xs 0x3e58 8 = Metadata.message ∧ read xs 0x3e60 8 = Metadata.argArray ∧
      LowerHex.Output Console.hexLayout Console.hexBuffer
        (Console.digitsRegs i.config (Console.childRegs r w xs) v)
        (FrameMeta.trackedStart i.config) q ds ∧
      Console.readable Allocation.imageBank
        (Node.Cpus.memory (LowerHex.deposit (Console.digitsStack (Console.childBytes r w xs))
          Console.hexBuffer.top ds) m) (Console.hexBuffer.sp+24) (q.get 14) ds.reverse ∧
      ReadOnly img (Node.Cpus.memory (LowerHex.deposit
        (Console.digitsStack (Console.childBytes r w xs)) Console.hexBuffer.top ds) m)⌝ ∗
      (frame q (LowerHex.deposit (Console.digitsStack (Console.childBytes r w xs))
        Console.hexBuffer.top ds) m).own (i.hart k) ∗
      real.pool (i.tailPool.takeRows Console.program.rows).free ∗
      windows img Console.program.rows ∗ i.tailFrame k img f rest

variable {img : Image} {n : Nat}

theorem toMessage (code : Console.Linked img) (record : i.recordAt k img n)
    (real : BootImage) (extra : IProp GF) :
    let cpu := i.hart k
    let f := i.handoffFile k
    let rest := iprop(Sbi.fallbackAt Reset.vector ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    resumeAt cpu c Console.hexLayout.pad ((i.messagePoint k img n).state f real rest) ⊢
    resumeAt cpu c KA.fmtWrite ((i.nestedPoint k img n).state f real rest) := by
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
  dsimp only [nestedPoint,messagePoint]
  unfold resumeAt tailFrame
  iintro HΦ Hc Hclk Hp HT ⟨%r, %xs, %m, %w, %facts, Hs, Hpool, #Hw, Hbase, Hchosen, Hfind,
    Hcells, Hroot, Htrap, HF, Hextra⟩
  obtain ⟨initial,_,report,ro⟩ := facts
  have pair := record initial
  have live : ReadOnly img (Node.Cpus.memory (Console.childBytes r w xs) m) :=
    ReadOnly.newStack ro _
  have enter := run_pathIn Console.imageWithin cpu _ cfg _ _ _ _ _
    (Console.innerRun r w code.data code.body pair ro) img code.checked.2.2.2.1
  have loop := Console.writeSlice svc (show BitVec.extractLsb' 0 2 (f .mtvec) = 0#2 by
    change BitVec.extractLsb' 0 2 Reset.vector = 0#2
    decide +kernel) Console.imageWithin code.loopOK cfg ready
    (Console.innerLive (Console.childRegs r w xs)) (code.body.tail live)
  icases hexWindows (GF := GF) img $$ Hw with Hhex
  icases rangeWindows (GF := GF) img $$ Hw with Hrange
  icases innerWindows (GF := GF) img $$ Hw with Hinner
  icases loopWindows (GF := GF) img $$ Hw with Hloop
  unfold resumeAt at enter loop
  iapply enter
  iframe Hinner Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT Hregs
  rw [show Sbi.post (Sbi.post (afterService f) requestPC) requestPC =
      Sbi.post (afterService f) requestPC by rfl] at loop
  iapply loop
  iframe Hloop Hc Hclk Hp HT Hregs Htrap HF
  iintro %v Hc Hclk Hp HT ⟨Hout,Htrap,HF⟩
  have digits := run_pathIn Console.imageWithin cpu _ cfg _ _ _ _ _
    (Console.toDigits r w v code.flags report.stack live) img code.checked.2.2.2.2.1
  unfold resumeAt Console.returned at digits
  iapply digits
  iframe Hrange Hc Hclk Hp HT Hout
  iintro Hc Hclk Hp HT Hdigits
  have pad := Console.toPad cpu cfg i.config (Console.childRegs r w xs) v
    (Console.digitsStack (Console.childBytes r w xs)) code.digits live img code.checked.2.2.2.2.2
  unfold resumeAt at pad
  iapply pad
  iframe Hhex Hc Hclk Hp HT Hdigits
  iintro Hc Hclk Hp HT ⟨%q,%ds,%out,Hpad⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists r, xs, m, w, v, q, ds
  isplit
  · ipureintro
    exact ⟨initial,report,FrameMeta.Extrema.fromReport report,pair.1,pair.2,out,
      out.readable (Console.hexValid code.digits live) (Console.digitsStack (Console.childBytes r w xs)),
      ReadOnly.newStack live _⟩
  iframe Hpad Hpool Hw Hbase Hchosen Hfind Hcells Hroot Htrap HF Hextra

theorem resumeMessage (code : Console.Linked img) (record : i.recordAt k img n)
    {real : BootImage} {σ : MState} {start : RegFile}
    (prev : i.logPrefix k (i.nestedPoint (GF := GF) k img n) real σ start) :
    i.logPrefix k (i.messagePoint (GF := GF) k img n) real σ start := by
  have cont := i.toMessage k code record real (unusedRegs (GF := GF) (i.hart k) start)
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
    (geo : Geometry.Suitable i.config)
    (prev : i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.nestedSupervisor (GF := GF) k img)) :
    i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.messageSupervisor (GF := GF) k img) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  have record : i.recordAt k img (ap + Metadata.suffixBlocks i.config) :=
    i.recordOfCopies k geo before.2.2
  exact ⟨ap,before,hit,fun f σ facts => i.resumeMessage k code record (finish f σ facts)⟩

theorem bootMessage (code : Console.Linked img) (a : Reset.Args)
    (geo : Geometry.Suitable i.config)
    (prev : i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.nestedReset (GF := GF) k img a)) :
    i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.messageReset (GF := GF) k img a) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  have record : i.recordAt k img (ap + Metadata.suffixBlocks i.config) :=
    i.recordOfCopies k geo before.2.2
  exact ⟨ap,before,hit,fun f g => ⟨(finish f g).1,i.resumeMessage k code record (finish f g).2⟩⟩

end M0.Runtime.Input
