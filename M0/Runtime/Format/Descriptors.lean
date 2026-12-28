import M0.Runtime.Format.Progress

/-! Compose the two formatter returns, serial release and descriptor
allocation on the same live state, with the post-ECALL configuration. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Node (frame)
open Console.Unlock (release)

set_option maxRecDepth 65536
set_option maxHeartbeats 7200000

variable [platform : Board] [Reset.StubWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def descriptorPoint (img : Image) (n : Nat) : Checkpoint GF where
  pc := descriptorPC i.config
  state f real rest := iprop%
    ∃ r xs m w u ys q out, ⌜program.run i.config.ram KA.nodeFind (i.tailStart k img f) n =
      some (KA.fmtWrite,frame r xs m) ∧ Report i.config (frame r xs m) ∧
      Console.RangeResult i.config r (Console.childBytes r w xs) u ys ∧
      Console.Unlock.Post i.config ys m q (release m) ∧
      Metadata.Descriptor.Resume i.config (frame q ys (release m)) ∧
      descriptorPost i.config real (frame q ys (release m)) out⌝ ∗
      out.own (i.hart k) ∗ real.pool i.descriptorPool.free ∗
      windows img Console.program.rows ∗ i.tailFrame k img f rest

variable {img : Image} {n : Nat}

omit [Reset.StubWindow] [CurCtx] in
private theorem unlockWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img (Early.code Console.Unlock.sites) := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  apply Replay.Program.subsetWindows
  intro s hs
  simp only [Console.reservedCode,List.mem_append,hs,or_true]

private theorem unlock (cpu : CPU) {cfg : MConf} (hc : Config (GF := GF) cfg)
    {b : BootConfig} {r q : RegMap} {xs ys : Bytes} {m : Memory}
    (rep : Report b (frame r xs m)) (sep : View.separated (Node.Cpus.memory ys m))
    (ret : Console.Returned r q FrameMeta.logSP) (gp : q.get 3 = r.get 3)
    (keep : ∀ j, 0x3d80 ≤ j → ys j = xs j) :
    path (GF := GF) cpu cfg Console.loggedPC ((frame q ys m).own cpu)
      (Early.code Console.Unlock.sites) FrameMeta.resumePC
      iprop(⌜Console.Unlock.Post b ys m (Console.Unlock.regs q ys) (release m)⌝ ∗
       (frame (Console.Unlock.regs q ys) ys (release m)).own cpu) := by
  obtain ⟨serial,ra⟩ := Console.beforeRelease rep keep
  obtain ⟨_,_,g,port,disabled,limit,_⟩ := rep.arguments
  exact Console.Unlock.valid cpu hc Console.imageWithin ret.stack (gp.trans g)
    ((ret.savedRegs 8 (by decide)).trans port) ((ret.savedRegs 9 (by decide)).trans disabled)
    ((ret.savedRegs 18 (by decide)).trans limit) ret.status sep serial ra

theorem toDescriptors (code : Console.Linked img) (geo : Geometry.Suitable i.config)
    (real : BootImage) (extra : IProp GF) :
    let cpu := i.hart k
    let f := i.handoffFile k
    let rest := iprop(Sbi.fallbackAt Reset.vector ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    resumeAt cpu c (descriptorPC i.config) ((i.descriptorPoint k img n).state f real rest) ⊢
    resumeAt cpu c Console.loggedPC ((i.loggedPoint k img n).state f real rest) := by
  let cpu := i.hart k
  let f := i.handoffFile k
  have seed := Reset.witnessAt cpu
  have before : Sbi.Ready (afterService f) := (seed.readyAt _ _).postReady _
  have base : Config (GF := GF) (afterService f) :=
    Sbi.post_config (HandoffAt.enabled (seed.handoffAt _ _)) (seed.readyAt _ _) _
  have cfg := Sbi.post_config base before requestPC
  dsimp only [loggedPoint,descriptorPoint]
  unfold resumeAt
  iintro HΦ Hc Hclk Hp HT ⟨%r, %xs, %m, %w, %u, %ys, %v, %facts, Hs, Hpool, #Hw, Hrest⟩
  obtain ⟨initial,rep,range,_,ret,gp,keep⟩ := facts
  have sep := i.separatedOutput k initial rep.capacity ys
  have run := unlock cpu cfg rep sep ret gp keep img code.unlockOK
  icases unlockWindows (GF := GF) img $$ Hw with Hcode
  unfold resumeAt at run
  iapply run
  iframe Hcode Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT ⟨%released,Hs⟩
  have pre := Console.afterRelease rep keep sep released
  obtain ⟨out,path,done⟩ := i.progress cpu cfg geo pre real code
  have advance := path img code.programCode.instructions
  unfold resumeAt at advance
  iapply advance
  iframe Hw Hc Hclk Hp HT Hs Hpool
  iintro Hc Hclk Hp HT ⟨Hout,Hremaining⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists r, xs, m, w, u, ys, Console.Unlock.regs (Console.finalRegs r w xs u v) ys, out
  isplit
  · ipureintro
    exact ⟨initial,rep,range,released,pre,done⟩
  iframe Hout Hremaining Hw Hrest

theorem resumeDescriptors (code : Console.Linked img) (geo : Geometry.Suitable i.config)
    {real : BootImage} {σ : MState} {start : RegFile}
    (prev : i.logPrefix k (i.loggedPoint (GF := GF) k img n) real σ start) :
    i.logPrefix k (i.descriptorPoint (GF := GF) k img n) real σ start := by
  have cont := i.toDescriptors k (n := n) code geo real (unusedRegs (GF := GF) (i.hart k) start)
  unfold logPrefix at prev ⊢
  dsimp only [loggedPoint,descriptorPoint] at prev cont ⊢
  iintro ⟨Hm,Hr,HT,HΦ⟩
  iapply prev
  iframe Hm Hr HT
  iapply cont $$ HΦ

def descriptorSupervisor (img : Image) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (σ : MState),
    let real := i.initial img (Reset.reference.overlay firmware)
    bootFacts real σ → i.logPrefix k (i.descriptorPoint (GF := GF) k img n) real σ (i.handoffFile k)

def descriptorReset (img : Image) (a : Reset.Args) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    bootShape real g state ∧
      i.logPrefix k (i.descriptorPoint (GF := GF) k img n) real state.m (state.m.regs (i.hart k))

theorem supervisorDescriptors (code : Console.Linked img) (geo : Geometry.Suitable i.config)
    (prev : i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.loggedSupervisor (GF := GF) k img)) :
    i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.descriptorSupervisor (GF := GF) k img) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f σ facts => i.resumeDescriptors k code geo (finish f σ facts)⟩

theorem bootDescriptors (code : Console.Linked img) (geo : Geometry.Suitable i.config) (a : Reset.Args)
    (prev : i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.loggedReset (GF := GF) k img a)) :
    i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.descriptorReset (GF := GF) k img a) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f g => ⟨(finish f g).1,i.resumeDescriptors k code geo (finish f g).2⟩⟩

end M0.Runtime.Input
