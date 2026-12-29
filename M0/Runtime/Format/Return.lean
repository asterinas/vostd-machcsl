import M0.Runtime.Kernel.Entry
import M0.Runtime.Format.Info

/-! Connect the deterministic replay to the first serial loop. A real
trap changes mepc, so its continuation uses the post-service machine
configuration while preserving the caller's memory and code resources. -/
namespace M0.Runtime.Input
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Early M0.Mapped Format
open Node (frame)

set_option maxHeartbeats 5200000
set_option maxRecDepth 65536

variable [platform : Board] [BootWindow] {dt : File} {pa : PAddr} {fw : Nat}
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

omit [BootWindow] [CurCtx] in
theorem writerWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img Console.writerCode := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  exact Replay.Program.subsetWindows img (fun _ h =>
    List.mem_append_right _ (List.mem_append_left _ h))

omit [BootWindow] [CurCtx] in
theorem loopWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img Console.code := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  exact Replay.Program.subsetWindows img (fun _ h =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h)))

omit [BootWindow] [CurCtx] in
theorem literalWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img (Early.code Console.literalSites) := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  exact Replay.Program.subsetWindows img (fun _ h =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))

omit [BootWindow] [CurCtx] in
theorem nextWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img (Early.code Console.nextSites) := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  exact Replay.Program.subsetWindows img (fun _ h =>
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ h))))

omit [BootWindow] [CurCtx] in
theorem innerWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img (Early.code Console.innerPath) := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  exact Replay.Program.subsetWindows img (fun _ h =>
    List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))))

omit [BootWindow] [CurCtx] in
theorem rangeWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img (Early.code Console.rangePath) := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  apply Replay.Program.subsetWindows
  intro s hs
  simp only [Console.reservedCode,List.mem_append,hs,true_or,or_true]

omit [BootWindow] [CurCtx] in
theorem hexWindows (img : Image) :
    windows (GF := GF) img Console.program.rows ⊢ windows img (Early.code Console.hexCode.sites) := by
  unfold Console.program
  rw [Replay.Program.rows_reserve]
  apply Replay.Program.subsetWindows
  intro s hs
  simp only [Console.reservedCode,List.mem_append,hs,true_or,or_true]

def reachesInfo (img : Image) (start : Checkpoint GF → Prop) (after : Nat → Prop) : Prop :=
  ∃ ap, let count := ap + Metadata.suffixBlocks i.config
        i.formatAt k img ap start ∧
        AtRequest img i.config (i.tailStart k img (i.handoffFile k)) count ∧
        after count

theorem toInfo (s : i.Firmware k GF) (code : Console.Linked img)
    (hit : AtRequest img i.config (i.tailStart k img (i.handoffFile k)) n)
    (real : BootImage) (extra : IProp GF) :
    let cpu := i.hart k
    let f := s.regs
    let rest := iprop(s.resource ∗ extra)
    resumeAt cpu (Sbi.post (afterService f) requestPC) Console.returnPC
      ((i.infoPoint k img n).state f real rest) ⊢
    resumeAt cpu (afterService f) requestPC
      ((i.tailPoint k img Console.program (requestGoal n)).state f real rest) := by
  let cpu := i.hart k
  let f := s.regs
  have ready : Sbi.Ready (afterService f) := s.ready.postReady _
  have cfg := Firmware.config i k s
  have eq : i.tailStart k img f = i.tailStart k img (i.handoffFile k) :=
    entryRegisters.start i k s.entry s.registers img
  rw [← eq] at hit
  obtain ⟨r,xs,m,initial,ro,run⟩ := hit
  have loop := Console.writeSlice s.service s.direct Console.imageWithin code.loopOK cfg ready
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

/-- The first console call changes MEPC. All later calls return at the same site. -/
def logConfig (f : RegFile) : MConf := Sbi.post (afterService f) requestPC

omit [BootWindow] in
/-- Compose a firmware-parametric step once, before selecting a launch mode. -/
theorem Flow.next {src dst : Checkpoint GF} {pre post : RegFile → MConf}
    {resume : KernelResume GF} (prev : i.Flow k img src pre)
    (step : ∀ (s : i.Firmware k GF) (firmware : BootImage) (extra : IProp GF),
      let real := i.initial img firmware
      let rest := iprop(s.resource ∗ extra)
      resume (i.hart k) (post s.regs) dst.pc (dst.state s.regs real rest) ⊢
        resumeAt (i.hart k) (pre s.regs) src.pc (src.state s.regs real rest)) :
    i.Flow k img dst post resume :=
  fun s firmware extra => (step s firmware extra).trans (prev s firmware extra)

theorem flowInfo (c : Reloc.Certificate img dt i.config.harts)
    (code : Console.Linked img) (fits : img.fits i.config = true) (h : Geometry.Suitable i.config) :
    i.reachesInfo (GF := GF) k img (fun pt => i.Flow k img pt)
      (fun count => i.Flow k img (i.infoPoint (GF := GF) k img count) logConfig) := by
  have mapped := Nat.le_trans (Nat.add_le_add_left i.supported.valid.header pa.toNat)
    (i.mappedOfSuitable h)
  have ok := i.geometryFits h code.linked.tailLayout fits
  obtain ⟨ap,call⟩ := i.certifiedConstants c h ok
  obtain ⟨⟨count,checked⟩,copies⟩ := i.fromCall k h mapped (callWithConstants.atCall i call)
  obtain ⟨_,accepted,result⟩ := i.checkBoot_sound k checked
  have before : i.formatAt (GF := GF) k img ap (fun pt => i.Flow k img pt) :=
    ⟨i.flowRun k code.linked.toProgramCode fits ok accepted,⟨count,result⟩,copies⟩
  have tag := i.reachesTag_of_format k h call before
    (fun _ => i.flowRun k (code.linked.toProgramCode.insert code.first) fits ok)
  have request := i.request_of_tag k h code.data tag
    (fun _ => i.flowRun k code.toOutputCode.program fits ok)
  obtain ⟨n,fmt,_,hit⟩ := request
  have run := i.flowRun (GF := GF) k code.programCode fits ok (i.acceptedRequest k hit)
  refine ⟨n,fmt,hit,Flow.next i k run ?_⟩
  exact fun s fw extra => i.toInfo k s code hit (i.initial img fw) extra

end M0.Runtime.Input
