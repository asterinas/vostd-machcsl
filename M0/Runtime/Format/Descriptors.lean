import M0.Runtime.Format.Kspace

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
  pc := kspacePC i.config
  state f real rest := iprop%
    ∃ r xs m w u ys q out t pool tree, ⌜Origin img i.config (i.tailStart k img f) n r xs m ∧
      Console.RangeResult i.config r (Console.childBytes r w xs) u ys ∧
      Console.Unlock.Post i.config ys m q (release m) ∧
      Metadata.Descriptor.Resume i.config (frame q ys (release m)) ∧
      descriptorPost i.config real (frame q ys (release m)) out ∧ kspacePost img i.config out t pool tree⌝ ∗
      t.own (i.hart k) ∗ i.metadataPool real pool tree ∗
      windows img Console.program.rows ∗ i.tailFrame k img f rest

variable {img : Image} {n : Nat}

omit [Reset.StubWindow] [CurCtx] in
private theorem postWindows (img : Image) {rows : Switch.Code}
    (sub : rows ⊆ Early.code Console.Unlock.sites ++ (Console.throughBorrow ++ Console.inventoryCode)) :
    windows (GF := GF) img Console.program.rows ⊢ windows img rows :=
  Replay.Program.subsetWindows img (fun _ h => Console.postRows (sub h))

theorem toDescriptors
    (code : Console.Linked img) (alloc : Kspace.ImageOK img)
    (fits : img.fits i.config = true) (geo : Geometry.Suitable i.config)
    (clear : tablesClear img = true)
    {real : BootImage} (loaded : img.Loaded real) (extra : IProp GF) :
    let cpu := i.hart k
    let f := i.handoffFile k
    let rest := iprop(Sbi.fallbackAt Reset.vector ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    Binary.resumeAt (metadataToken i.config cpu) cpu c (kspacePC i.config) ((i.descriptorPoint k img n).state f real rest) ⊢
    resumeAt cpu c Console.loggedPC ((i.loggedPoint k img n).state f real rest) := by
  let cpu := i.hart k
  let f := i.handoffFile k
  have seed := Reset.witnessAt cpu
  have before : Sbi.Ready (afterService f) := (seed.readyAt _ _).postReady _
  have base : Config (GF := GF) (afterService f) :=
    Sbi.post_config (HandoffAt.enabled (seed.handoffAt _ _)) (seed.readyAt _ _) _
  have cfg := Sbi.post_config base before requestPC
  dsimp only [loggedPoint,descriptorPoint]
  unfold Binary.resumeAt resumeAt tailFrame
  iintro HΦ Hc Hclk Hp HT ⟨%r, %xs, %m, %w, %u, %ys, %v, %facts, Hs, Hpool, #Hw,
    Hbase,Hchosen,Hfind,Hcells,Hroot,Htrap,Hrest⟩
  obtain ⟨initial,range,ro,ret,gp,keep⟩ := facts
  have run := Console.unlockDescriptors cpu cfg initial.post ret gp keep img code.unlockOK
  icases postWindows (GF := GF) img (rows := Early.code Console.Unlock.sites)
    (fun _ h => List.mem_append_left _ h) $$ Hw with Hcode
  unfold resumeAt at run
  iapply run
  iframe Hcode Hc Hclk Hp HT Hs
  iintro Hc Hclk Hp HT ⟨%result,Hs⟩
  obtain ⟨released,ready⟩ := result
  obtain ⟨out,path,done⟩ := i.progress cpu cfg geo ready.resume real code
  have advance := path img code.programCode.instructions
  unfold resumeAt at advance
  iapply advance
  iframe Hw Hc Hclk Hp HT Hs Hpool
  iintro Hc Hclk Hp HT ⟨Hout,Hremaining⟩
  icases i.rootEntries (GF := GF) geo code.linked.toParser fits loaded clear $$ Hremaining with Hscan
  have supply := Metadata.Borrow.Captured.Supply.afterMetadata (i.plan geo)
    (i.scanCursors geo code.programCode) (i.remainingAbove geo)
  have ok := code.throughOK
  rw [codeOK_append,Bool.and_eq_true] at ok
  have start := i.enterBorrow cpu cfg geo ready done supply img ok.1
  icases postWindows (GF := GF) img (rows := Console.throughBorrow ++ Console.inventoryCode)
    (fun _ h => List.mem_append_right _ h) $$ Hw with Hafter
  icases windows_append img Console.throughBorrow Console.inventoryCode $$ Hafter with ⟨Hborrow,Huse⟩
  unfold Binary.resumeAt at start
  iapply start
  iframe Hborrow Hc Hclk Hp HT Hout Hroot Hscan
  iintro Hc Hclk Hp HT ⟨%q',%pool,%tree,%prior,Hq,Hroot,Hscan⟩
  have jumps := Metadata.Mark.Jump.atResume code.jumps ro released
  have globals := FrameAllocator.Feed.Globals.resume initial.post (ro.newStack xs) released
  have use := i.readInventory cpu cfg geo ready jumps globals
    ⟨ys,Console.Unlock.release m,rfl⟩ done supply prior img ok.2
  unfold Binary.resumeAt at use
  iapply use
  iframe Huse Hc Hclk Hp HT Hq Hscan
  iintro Hc Hclk Hp HT ⟨%z,%submitted,Hz,Hscan⟩
  have cache (all : mappedAll i.config) : Kspace.Cache.Seed img z.mem := by
    have run := done
    unfold descriptorPost at run
    rw [(i.descriptorAll geo).mpr all.1] at run
    exact (initial.cache.release released).metadata (i.plan geo) all ready.gp run submitted
  have account := toKspace (i.logSession (GF := GF) k code) alloc (i.plan geo) i.supported.bank submitted cache
  unfold Binary.resumeAt at account
  icases Hrest with ⟨HF,Hextra⟩
  iapply account
  iframe Hw Hc Hclk Hp HT Hz Htrap HF
  iintro Hc Hclk Hp HT ⟨%t,%reached,Ht,Htrap,HF⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists r, xs, m, w, u, ys, Console.Unlock.regs (Console.finalRegs r w xs u v) ys, out, t, pool, tree
  isplit
  · ipureintro
    exact ⟨initial,range,released,ready.resume,done,reached⟩
  iframe Ht Hscan Hw Hbase Hchosen Hfind Hcells Hroot Htrap HF Hextra

/-- Both entry modes return the same mapping at the descriptor checkpoint. -/
def descriptorPrefix (img : Image) (n : Nat) (real : BootImage) (σ : MState) (start : RegFile) :=
  i.logPrefix k (i.descriptorPoint (GF := GF) k img n) real σ start
    (Binary.resumeAt (metadataToken i.config (i.hart k)))

theorem resumeDescriptors
    (code : Console.Linked img) (alloc : Kspace.ImageOK img)
    (fits : img.fits i.config = true) (geo : Geometry.Suitable i.config)
    (clear : tablesClear img = true)
    {real : BootImage} (loaded : img.Loaded real) {σ : MState} {start : RegFile}
    (prev : i.logPrefix k (i.loggedPoint (GF := GF) k img n) real σ start) :
    i.descriptorPrefix (GF := GF) k img n real σ start := by
  have cont := i.toDescriptors k (n := n) code alloc fits geo clear loaded (unusedRegs (GF := GF) (i.hart k) start)
  unfold descriptorPrefix
  unfold logPrefix at prev ⊢
  dsimp only [loggedPoint,descriptorPoint] at prev cont ⊢
  iintro ⟨Hm,Hr,HT,HΦ⟩
  iapply prev
  iframe Hm Hr HT
  iapply cont $$ HΦ

def descriptorSupervisor (img : Image) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (σ : MState),
    let real := i.initial img (Reset.reference.overlay firmware)
    bootFacts real σ → i.descriptorPrefix (GF := GF) k img n real σ (i.handoffFile k)

def descriptorReset (img : Image) (a : Reset.Args) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    bootShape real g state ∧
      i.descriptorPrefix (GF := GF) k img n real state.m (state.m.regs (i.hart k))

theorem supervisorDescriptors
    (code : Console.Linked img) (alloc : Kspace.ImageOK img)
    (fits : img.fits i.config = true) (geo : Geometry.Suitable i.config)
    (clear : tablesClear img = true)
    (prev : i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.loggedSupervisor (GF := GF) k img)) :
    i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.descriptorSupervisor (GF := GF) k img) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f σ facts => i.resumeDescriptors k code alloc fits geo clear
    (i.loaded img (Reset.reference.overlay f) fits) (finish f σ facts)⟩

theorem bootDescriptors
    (code : Console.Linked img) (alloc : Kspace.ImageOK img)
    (fits : img.fits i.config = true) (geo : Geometry.Suitable i.config) (a : Reset.Args)
    (clear : tablesClear img = true)
    (prev : i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.loggedReset (GF := GF) k img a)) :
    i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.descriptorReset (GF := GF) k img a) := by
  obtain ⟨ap,before,hit,finish⟩ := prev
  exact ⟨ap,before,hit,fun f g => ⟨(finish f g).1,i.resumeDescriptors k code alloc fits geo clear
    (i.loaded img (a.overlay f) fits) (finish f g).2⟩⟩

end M0.Runtime.Input
