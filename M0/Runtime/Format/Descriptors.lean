import M0.Runtime.Format.Borrow

/-! Compose the two formatter returns, serial release and descriptor
allocation on the same live state. Enter the boot page table borrower
only after initializing the complete array. -/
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
  pc := metadataPC i.config
  state f real rest := iprop%
    ∃ r xs m w u ys q out t, ⌜program.run i.config.ram KA.nodeFind (i.tailStart k img f) n =
      some (KA.fmtWrite,frame r xs m) ∧ Report i.config (frame r xs m) ∧
      Console.RangeResult i.config r (Console.childBytes r w xs) u ys ∧
      Console.Unlock.Post i.config ys m q (release m) ∧
      Metadata.Descriptor.Resume i.config (frame q ys (release m)) ∧
      descriptorPost i.config real (frame q ys (release m)) out ∧ metadataPost i.config out t⌝ ∗
      t.own (i.hart k) ∗ i.scanPool real ∗
      windows img Console.program.rows ∗ i.tailFrame k img f rest

variable {img : Image} {n : Nat}

omit [Reset.StubWindow] [CurCtx] in
private theorem postWindows (img : Image) {rows : Switch.Code}
    (sub : rows ⊆ Early.code Console.Unlock.sites ++ Console.borrowCode) :
    windows (GF := GF) img Console.program.rows ⊢ windows img rows := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  apply Replay.Program.subsetWindows
  intro s hs
  have mem := List.mem_append.mp (sub hs)
  simp only [Console.reservedCode,List.mem_append]
  simp only [mem,or_true]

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

theorem toDescriptors (cert : Reloc.Certificate img dt i.config.harts)
    (code : Console.Linked img) (fits : img.fits i.config = true) (geo : Geometry.Suitable i.config)
    (clear : Metadata.Borrow.Skip.rootClear img = true)
    {real : BootImage} (loaded : img.Loaded real) (extra : IProp GF) :
    let cpu := i.hart k
    let f := i.handoffFile k
    let rest := iprop(Sbi.fallbackAt Reset.vector ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    resumeAt cpu c (metadataPC i.config) ((i.descriptorPoint k img n).state f real rest) ⊢
    resumeAt cpu c Console.loggedPC ((i.loggedPoint k img n).state f real rest) := by
  let cpu := i.hart k
  let f := i.handoffFile k
  have seed := Reset.witnessAt cpu
  have before : Sbi.Ready (afterService f) := (seed.readyAt _ _).postReady _
  have base : Config (GF := GF) (afterService f) :=
    Sbi.post_config (HandoffAt.enabled (seed.handoffAt _ _)) (seed.readyAt _ _) _
  have cfg := Sbi.post_config base before requestPC
  dsimp only [loggedPoint,descriptorPoint]
  unfold resumeAt tailFrame
  iintro HΦ Hc Hclk Hp HT ⟨%r, %xs, %m, %w, %u, %ys, %v, %facts, Hs, Hpool, #Hw,
    Hbase,Hchosen,Hfind,Hcells,Hroot,Htrap,Hrest⟩
  obtain ⟨initial,rep,range,_,ret,gp,keep⟩ := facts
  have sep := i.separatedOutput k initial rep.capacity ys
  have run := unlock cpu cfg rep sep ret gp keep img code.unlockOK
  icases postWindows (GF := GF) img (rows := Early.code Console.Unlock.sites)
    (fun _ h => List.mem_append_left _ h) $$ Hw with Hcode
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
  icases i.rootEntries (GF := GF) geo code.linked.toParser fits loaded clear $$ Hremaining with Hscan
  have read := i.preemptAtResume k geo initial released
  have cells := i.firstAtFormat k cert geo (i.geometryFits geo code.linked.tailLayout fits) initial
  have start := i.enterBorrow cpu cfg geo pre cells released read done img code.borrowOK
  icases postWindows (GF := GF) img (rows := Console.borrowCode)
    (fun _ h => List.mem_append_right _ h) $$ Hw with Hborrow
  unfold resumeAt at start
  iapply start
  iframe Hborrow Hc Hclk Hp HT Hout Hroot Hscan
  iintro Hc Hclk Hp HT ⟨%t,%reached,Ht,Hroot,Hscan⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists r, xs, m, w, u, ys, Console.Unlock.regs (Console.finalRegs r w xs u v) ys, out, t
  isplit
  · ipureintro
    exact ⟨initial,rep,range,released,pre,done,reached⟩
  iframe Ht Hscan Hw Hbase Hchosen Hfind Hcells Hroot Htrap Hrest

theorem resumeDescriptors (cert : Reloc.Certificate img dt i.config.harts)
    (code : Console.Linked img) (fits : img.fits i.config = true) (geo : Geometry.Suitable i.config)
    (clear : Metadata.Borrow.Skip.rootClear img = true)
    {real : BootImage} (loaded : img.Loaded real) {σ : MState} {start : RegFile}
    (prev : i.logPrefix k (i.loggedPoint (GF := GF) k img n) real σ start) :
    i.logPrefix k (i.descriptorPoint (GF := GF) k img n) real σ start := by
  have cont := i.toDescriptors k (n := n) cert code fits geo clear loaded (unusedRegs (GF := GF) (i.hart k) start)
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

theorem supervisorDescriptors (cert : Reloc.Certificate img dt i.config.harts)
    (code : Console.Linked img) (fits : img.fits i.config = true) (geo : Geometry.Suitable i.config)
    (clear : Metadata.Borrow.Skip.rootClear img = true)
    (prev : i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.loggedSupervisor (GF := GF) k img)) :
    i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.descriptorSupervisor (GF := GF) k img) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f σ facts => i.resumeDescriptors k cert code fits geo clear
    (i.loaded img (Reset.reference.overlay f) fits) (finish f σ facts)⟩

theorem bootDescriptors (cert : Reloc.Certificate img dt i.config.harts)
    (code : Console.Linked img) (fits : img.fits i.config = true) (geo : Geometry.Suitable i.config) (a : Reset.Args)
    (clear : Metadata.Borrow.Skip.rootClear img = true)
    (prev : i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.loggedReset (GF := GF) k img a)) :
    i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.descriptorReset (GF := GF) k img a) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f g => ⟨(finish f g).1,i.resumeDescriptors k cert code fits geo clear
    (i.loaded img (a.overlay f) fits) (finish f g).2⟩⟩

end M0.Runtime.Input
