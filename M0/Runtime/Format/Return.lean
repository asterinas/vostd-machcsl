import M0.Runtime.Format.Info

/-! Connect the deterministic replay to the first serial loop. A real
trap changes mepc, so its continuation uses the post-service machine
configuration while preserving the caller's memory and code resources. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Node (frame)

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

variable [platform : Board] [Reset.StubWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Keep the exact prefix and request for both formatter checkpoints.
All access to the parser-independent state uses `Origin.post` and `Origin.cache`. -/
def writerOrigin (img : Image) (f : RegFile) (n : Nat) (r : RegMap) (xs : Bytes) (m : Memory) : Prop :=
  Origin img i.config (i.tailStart k img f) n r xs m ∧
    toWriter.run i.config.ram KA.nodeFind (i.tailStart k img f) (n+2) =
      some (requestPC,frame (request r) (buffer r xs) m)

/-- The exact pre-call state is determined by replay. The four SBI calls
leave the output slice in memory and return zero to the formatter. -/
def infoPoint (img : Image) (n : Nat) : Checkpoint GF where
  pc := Console.returnPC
  state f real rest := iprop%
    ∃ r xs m v, ⌜i.writerOrigin k img f n r xs m ∧
      ReadOnly img (Node.Cpus.memory (buffer r xs) m)⌝ ∗
      (frame (Console.sent (request r) (infoText+4) v) (buffer r xs) m).own (i.hart k) ∗
      real.pool (i.tailPool.takeRows Console.program.rows).free ∗
      windows img Console.program.rows ∗ i.tailFrame k img f rest

variable {img : Image} {n : Nat}

omit [Reset.StubWindow] [CurCtx] in
theorem writerWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img Console.writerCode := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  exact Replay.Program.subsetWindows img (fun _ h =>
    List.mem_append_right _ (List.mem_append_left _ h))

omit [Reset.StubWindow] [CurCtx] in
theorem loopWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img Console.code := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  exact Replay.Program.subsetWindows img (fun _ h =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h)))

omit [Reset.StubWindow] [CurCtx] in
theorem literalWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img (Early.code Console.literalSites) := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  exact Replay.Program.subsetWindows img (fun _ h =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))

omit [Reset.StubWindow] [CurCtx] in
theorem nextWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img (Early.code Console.nextSites) := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  exact Replay.Program.subsetWindows img (fun _ h =>
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ h))))

omit [Reset.StubWindow] [CurCtx] in
theorem innerWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img (Early.code Console.innerPath) := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  exact Replay.Program.subsetWindows img (fun _ h =>
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))))

omit [Reset.StubWindow] [CurCtx] in
theorem rangeWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img (Early.code Console.rangePath) := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  apply Replay.Program.subsetWindows
  intro s hs
  simp only [Console.reservedCode,List.mem_append,hs,true_or,or_true]

omit [Reset.StubWindow] [CurCtx] in
theorem hexWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img (Early.code Console.hexCode.sites) := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  apply Replay.Program.subsetWindows
  intro s hs
  simp only [Console.reservedCode,List.mem_append,hs,true_or,or_true]

theorem toInfo (code : Console.Linked img)
    (hit : AtRequest img i.config (i.tailStart k img (i.handoffFile k)) n)
    (real : BootImage) (extra : IProp GF) :
    let cpu := i.hart k
    let f := i.handoffFile k
    let rest := iprop(Sbi.fallbackAt Reset.vector ∗ extra)
    resumeAt cpu (Sbi.post (afterService f) requestPC) Console.returnPC
      ((i.infoPoint k img n).state f real rest) ⊢
    resumeAt cpu (afterService f) requestPC
      ((i.tailPoint k img Console.program (requestGoal n)).state f real rest) := by
  let cpu := i.hart k
  let f := i.handoffFile k
  have seed := Reset.witnessAt cpu
  have ready : Sbi.Ready (afterService f) := (seed.readyAt _ _).postReady _
  have cfg : Config (GF := GF) (afterService f) :=
    Sbi.post_config (HandoffAt.enabled (seed.handoffAt _ _)) (seed.readyAt _ _) _
  have svc : Sbi.Service cpu (f .mtvec) (Sbi.fallbackAt (GF := GF) Reset.vector) :=
    Sbi.fallback_service_at cpu Reset.vector (Reset.StubWindow.ram (by decide)) (by decide)
  obtain ⟨r,xs,m,initial,ro,run⟩ := hit
  have loop := Console.writeSlice svc (show BitVec.extractLsb' 0 2 (f .mtvec) = 0#2 by
    change BitVec.extractLsb' 0 2 Reset.vector = 0#2
    decide +kernel) Console.imageWithin code.loopOK cfg ready
    (Console.requestLive r) (Console.message code.info ro)
  dsimp only [infoPoint,tailPoint]
  unfold resumeAt tailFrame
  iintro HΦ Hc Hclk Hp HT ⟨%t, %checked, Hs, Hpool, #Hw, Hbase, Hchosen, Hfind, Hcells, Hroot,
    Htrap, HF, Hextra⟩
  have same : toWriter.run i.config.ram KA.nodeFind (i.tailStart k img f) (n+2) =
      some (requestPC,t) := (Replay.Program.run_reserve _ _ _ _ _ _).symm.trans checked.2
  obtain rfl := (Prod.mk.inj (Option.some.inj (same.symm.trans run))).2
  icases loopWindows (GF := GF) img $$ Hw with Hloop
  unfold resumeAt at loop
  iapply loop
  iframe Hloop Hc Hclk Hp HT Hs Htrap HF
  iintro %v Hc Hclk Hp HT ⟨Hout,Htrap,HF⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists r, xs, m, v
  isplit
  · ipureintro
    exact ⟨⟨initial,run⟩,ro⟩
  iframe Hout Hpool Hw Hbase Hchosen Hfind Hcells Hroot Htrap HF Hextra

/-- A prefix followed by the console service has a new MEPC. -/
def logPrefix (dst : Checkpoint GF) (real : BootImage) (σ : MState) (start : RegFile)
    (resume : CPU → MConf → PAddr → IProp GF → IProp GF := Mapped.resumeAt) : Prop :=
  let cpu := i.hart k
  let f := i.handoffFile k
  memCells (MachGS.era (hlc := hlc) (GF := GF)) σ.mem ∗
    regCellsNoPins (regName (GF := GF) cpu) start ∗ ctxTok cpu curCtx ∗
    resume cpu (Sbi.post (afterService f) requestPC) dst.pc
      (dst.state f real iprop(Sbi.fallbackAt Reset.vector ∗ unusedRegs cpu start))
    ⊢ wpLoop (GF := GF) cpu

def infoPrefix (img : Image) (n : Nat) (real : BootImage) (σ : MState) (start : RegFile) :=
  i.logPrefix k (i.infoPoint (GF := GF) k img n) real σ start

theorem resumeInfo (code : Console.Linked img)
    (hit : AtRequest img i.config (i.tailStart k img (i.handoffFile k)) n)
    {real : BootImage} {σ : MState} {start : RegFile}
    (prev : i.prefixTo k (i.tailPoint (GF := GF) k img Console.program (requestGoal n))
      real σ start (i.handoffFile k)) :
    i.infoPrefix (GF := GF) k img n real σ start := by
  have cont := i.toInfo k code hit real (unusedRegs (GF := GF) (i.hart k) start)
  unfold prefixTo at prev
  dsimp only [tailPoint,requestGoal] at prev cont
  unfold infoPrefix logPrefix
  dsimp only [infoPoint] at cont ⊢
  iintro ⟨Hm,Hr,HT,HΦ⟩
  iapply prev
  iframe Hm Hr HT
  iapply cont $$ HΦ

def infoSupervisor (img : Image) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (σ : MState),
    let real := i.initial img (Reset.reference.overlay firmware)
    bootFacts real σ → i.infoPrefix (GF := GF) k img n real σ (i.handoffFile k)

def infoReset (img : Image) (a : Reset.Args) (n : Nat) : Prop :=
  ∀ (firmware : BootImage) (g : GState),
    let real := i.initial img (a.overlay firmware)
    let state := bootWitness real g
    bootShape real g state ∧
      i.infoPrefix (GF := GF) k img n real state.m (state.m.regs (i.hart k))

def reachesInfo (img : Image) (start : Checkpoint GF → Prop) (after : Nat → Prop) : Prop :=
  ∃ ap, let count := ap + Metadata.suffixBlocks i.config
        i.formatAt k img ap start ∧
        AtRequest img i.config (i.tailStart k img (i.handoffFile k)) count ∧
        after count

variable (c : Reloc.Certificate img dt i.config.harts)
    (code : Console.Linked img) (fits : img.fits i.config = true) (h : Geometry.Suitable i.config)

include c code fits h in
theorem supervisorInfo (reserved : Reset.pc.toNat + Reset.size ≤ i.config.kernelFloor) :
    i.reachesInfo (GF := GF) k img (i.supervisorTo k img) (i.infoSupervisor (GF := GF) k img) := by
  have mapped := Nat.le_trans (Nat.add_le_add_left i.supported.valid.header pa.toNat)
    (i.mappedOfSuitable h)
  obtain ⟨ap,before,_,hit⟩ := i.supervisorRequest (GF := GF) k c code.toOutputCode fits h reserved
  have run := i.supervisorRun (GF := GF) k img Console.program _ code.programCode fits reserved mapped
    (i.geometryFits h code.linked.tailLayout fits) (i.acceptedRequest k hit)
  refine ⟨ap,before,hit,?_⟩
  intro f σ
  dsimp only
  intro facts
  exact i.resumeInfo k code hit (run f σ facts)

include c code fits h in
theorem bootInfo (a : Reset.Args) (args : i.Stub k a) :
    i.reachesInfo (GF := GF) k img (i.bootTo k a img) (i.infoReset (GF := GF) k img a) := by
  obtain ⟨ap,before,_,hit⟩ := i.bootRequest (GF := GF) k c code.toOutputCode fits h a args
  have run := i.bootRun (GF := GF) k img Console.program _ a args code.programCode fits
    (i.geometryFits h code.linked.tailLayout fits) (i.acceptedRequest k hit)
  refine ⟨ap,before,hit,?_⟩
  intro f g
  have initial := run f g
  dsimp only at initial ⊢
  have hf : Reset.landAt a.hid a.blob (bootLand (i.hart k)) = i.handoffFile k := by
    rw [args.id,args.address]
    rfl
  refine ⟨initial.1,i.resumeInfo k code hit ?_⟩
  rw [← hf]
  exact initial.2.1

end M0.Runtime.Input
