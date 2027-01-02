import Verification.M0.FirstLeaf
import M0.Runtime.Kspace.Table.Boot.KernelStart.Continue
import M0.Runtime.Late.Rcu.Monitor.Resize.Installed

/-! Extend the ordinary startup route through every full 1 GiB direct-map
store, then the 2 MiB and 4 KiB stores required to reach the limit.
Both launch modes use the same live execution.
The occupied root, incomplete batches and AP spill remain separate exits. -/
namespace M0.FileChecks
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Runtime M0.Artifact
open M0.Runtime.Metadata M0.Runtime.Metadata.Borrow Kspace.Table
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

/-- Conditions for the first vacant leaf, stated entirely on the boot configuration. -/
structure DirectReady (b : BootConfig) : Prop where
  active : Boot.active b
  writable : Boot.Writable (Kspace.Refill.block b)
  enough : Boot.enough b = true
  small : b.limit.toNat < 2^39

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {dt : File} {pa : PAddr} {fw hid : Nat}

section
variable (i : Input machine dt pa fw) (k : Fin i.config.harts)

/-- The direct map covers the physical interval. A pending descriptor
request keeps its cursor. Once that range is complete we reach either a
kernel table allocation request or the RCU mask's resize or growth call. -/
def directPoint (n : Nat) : Checkpoint GF where
  pc := Runtime.Late.Rcu.Monitor.Resize.checkpoint i.config
  state f real rest :=
    let b := i.config
    let a := Kspace.Refill.block b
    iprop(∃ out t pool tree x word parent u v, ⌜i.descriptorHistory k image n f real out ∧
      Input.kspacePost image b out t pool tree ∧ DirectMap.PTE.Encode.ISA t.mem word b.harts ∧
      Boot.KernelStart.Returned image b t u pool a x word parent ∧
      Runtime.Late.Rcu.Monitor.Resize.Boundary b u v⌝ ∗
      v.own (i.hart k) ∗ bytesPointsTo (KA.bootL3+0xff8) 8 (DFrac.own 1) 0 ∗
      Runtime.Late.Rcu.finalToken b real pool a word parent (i.hart k) Pointer.bothDone.atLevel ∗
      windows image Runtime.Format.Console.program.rows ∗
      i.tailFrame k image f rest)

def directConfig (b : BootConfig) (f : RegFile) :=
  Boot.KernelStart.finalConfig b (Kspace.Refill.block b) (Input.logConfig f)

omit [Board] [CurCtx] in
theorem activationSites : Boot.KernelResume.Activate.reserve ⊆ Runtime.Format.Console.program.rows := by
  intro row hit
  apply Boot.descriptorSites
  simp only [Boot.descriptorRows,List.mem_append,hit,or_true,true_or]

/-- The checkpoint owns either the boot translations or the installed
table. Carry that ownership inside the existential over allocated pages. -/
def directResume : Input.KernelResume GF := fun cpu cfg pc Q =>
  iprop(confCells cpu (DFrac.own 1) .Supervisor cfg -∗ clockCells cpu -∗ pcIs cpu pc -∗ Q -∗ wpLoop cpu)

theorem continueDirect [BootWindow] {n : Nat} (geo : Geometry.Suitable i.config)
    (ready : DirectReady i.config)
    (prev : i.Flow k image (i.descriptorPoint k image n) Input.logConfig
      (Binary.resumeAt (Input.metadataToken (GF := GF) i.config (i.hart k)))) :
    i.Flow k image (directPoint (GF := GF) i k n) (directConfig i.config) directResume := by
  intro s firmware extra
  have cfg : Config (GF := GF) (Input.logConfig s.regs) :=
    Sbi.post_config (Input.Firmware.config i k s) (s.ready.postReady _) _
  have before := prev s firmware extra
  dsimp only [directPoint,Input.descriptorPoint,directResume,directConfig] at before ⊢
  unfold Binary.resumeAt at before
  iintro HΦ
  iapply before
  iintro Hc Hclk Hp HT ⟨%out,%t,%pool,%tree,%facts,Ht,Hpool,#Hw,Htail⟩
  obtain ⟨history,post⟩ := facts
  obtain ⟨x,word,isa,call⟩ := linearMap (real := i.initial image firmware) (i.hart k) cfg
    (i.plan geo) i.supported.bank ready.active ready.writable ready.enough post ready.small
    (Descriptor.selected i geo)
  unfold Binary.resumeAt at call
  have poolEq := show i.kspacePool (GF := GF) (i.initial image firmware) pool tree =
      iprop(bytesPointsTo (KA.bootL3+0xff8) 8 (DFrac.own 1) 0 ∗
        Boot.remaining i.config (i.initial image firmware) pool (Kspace.Refill.block i.config)) by
    rw [Input.kspacePool,ite_eq_left ready.active,Boot.resources,ite_eq_left ready.writable]
  rw [poolEq]
  icases Hpool with ⟨Hslot,Hrest⟩
  iapply call
  iframe Hw Hc Hclk Hp HT Ht Hrest
  iintro Hc Hclk Hp HT ⟨%parent,%u,%mapped,Hu,Hpages⟩
  have token : Tree.token (GF := GF) (i.hart k) i.config Pointer.bothDone.atLevel =
      Input.metadataToken i.config (i.hart k) := (ite_eq_left ready.active.1).symm
  have switchSites : Boot.KernelStart.activationRows ⊆ Runtime.Format.Console.program.rows :=
    List.Subset.trans Boot.KernelResume.Switch.included activationSites
  have returnSites : Boot.KernelStart.resumeRows ⊆ Runtime.Format.Console.program.rows :=
    List.Subset.trans Boot.KernelStart.resumeIncluded activationSites
  have switch := Boot.KernelStart.activate (rsw := Pointer.bothDone.atLevel) (i.hart k) cfg
    Runtime.Format.Console.imageWithin (i.plan geo) ready.active.1.1 i.supported.bank mapped image
    (Early.codeOK_subset image consoleCode.programCode.instructions (fun _ hit => switchSites hit))
  rw [token] at switch
  unfold Binary.resumeAt at switch
  have fetch : windows (GF := GF) image Runtime.Format.Console.program.rows ⊢
      windows image Boot.KernelStart.activationRows :=
    Replay.Program.subsetWindows image (fun _ hit => switchSites hit)
  ihave Hfetch := fetch $$ Hw
  iapply switch
  iframe Hfetch Hc Hclk Hp HT Hu
  iintro Hc Hclk Hp HT ⟨%z,%installed,Hz⟩
  have small : Cursor.wide i.config.limit = false :=
    decide_eq_false (Nat.not_le_of_lt ready.small)
  have last := Boot.KernelStart.resumeCaller (b := i.config) (rsw := Pointer.bothDone.atLevel)
    (real := i.initial image firmware) (i.hart k) cfg Runtime.Format.Console.imageWithin
    i.supported.bank installed small image
    (Early.codeOK_subset image consoleCode.programCode.instructions (fun _ hit => returnSites hit))
  rw [token] at last
  unfold Binary.resumeAt at last
  have tail : windows (GF := GF) image Runtime.Format.Console.program.rows ⊢
      windows image Boot.KernelStart.resumeRows :=
    Replay.Program.subsetWindows image (fun _ hit => returnSites hit)
  ihave Hcode := tail $$ Hw
  iapply last
  iframe Hcode Hc Hclk Hp HT Hz Hpages
  iintro Hc Hclk Hp Hresources ⟨%result,%returned,Hresult⟩
  have claim := Runtime.Late.Rcu.advance (rsw := Pointer.bothDone.atLevel)
    (real := i.initial image firmware) (i.hart k) cfg (i.plan geo) i.supported.bank
    returned small image (Early.codeOK_subset image consoleCode.programCode.instructions
      (fun _ hit => Runtime.Late.Rcu.reserved hit))
  unfold Binary.resumeAt at claim
  have sites : windows (GF := GF) image Runtime.Format.Console.program.rows ⊢
      windows image Runtime.Late.Rcu.claimRows :=
    Replay.Program.subsetWindows image (fun _ hit => Runtime.Late.Rcu.reserved hit)
  ihave Hclaim := sites $$ Hw
  iapply claim
  iframe Hclaim Hc Hclk Hp Hresources Hresult
  iintro Hc Hclk Hp Hresources Hresult
  have run := Runtime.Late.Rcu.Monitor.advance (rsw := Pointer.bothDone.atLevel)
    (real := i.initial image firmware) (i.hart k) cfg (i.plan geo) i.supported.bank
    returned small image (Early.codeOK_subset image consoleCode.programCode.instructions
      (fun _ hit => Runtime.Late.Rcu.Monitor.reserved _ hit))
  unfold Binary.resumeAt at run
  have monitor : windows (GF := GF) image Runtime.Format.Console.program.rows ⊢
      windows image (Runtime.Late.Rcu.Monitor.rows (Runtime.Late.Rcu.cpuCount i.config)) :=
    Replay.Program.subsetWindows image (fun _ hit => Runtime.Late.Rcu.Monitor.reserved _ hit)
  ihave Hmonitor := monitor $$ Hw
  iapply run
  iframe Hmonitor Hc Hclk Hp Hresources Hresult
  iintro Hc Hclk Hp Hresources Hresult
  obtain ⟨exit,boundary,step⟩ := Runtime.Late.Rcu.Monitor.Resize.advance
    (rsw := Pointer.bothDone.atLevel) (real := i.initial image firmware)
    (i.hart k) cfg (i.plan geo) i.supported.bank returned small
  have call := step image (Early.codeOK_subset image consoleCode.programCode.instructions
    (fun _ hit => Runtime.Late.Rcu.Monitor.Resize.reserved hit))
  unfold Binary.resumeAt at call
  have inlineSites : windows (GF := GF) image Runtime.Format.Console.program.rows ⊢
      windows image Runtime.Late.Rcu.Monitor.Resize.rows :=
    Replay.Program.subsetWindows image (fun _ hit => Runtime.Late.Rcu.Monitor.Resize.reserved hit)
  ihave Hresize := inlineSites $$ Hw
  iapply call
  iframe Hresize Hc Hclk Hp Hresources Hresult
  iintro Hc Hclk Hp Hresources Hresult
  iapply HΦ $$ Hc Hclk Hp
  iexists out,t,pool,tree,x,word,parent,result,exit
  isplit
  · ipureintro
    exact ⟨history,post,isa,returned,boundary⟩
  iframe Hresult Hslot Hresources Hw Htail

end

theorem LogSafety.directFlow [BootWindow] (log : LogSafety (GF := GF) dt)
    (s : Selection machine dt pa fw hid) (fits : image.fits s.input.config = true)
    (geo : Geometry.Suitable s.input.config) (ready : DirectReady s.input.config) :
    ∃ n, s.input.Flow s.index image (directPoint (GF := GF) s.input s.index n) (directConfig s.input.config)
      directResume := by
  have result := log.run s fits (.inl geo)
  rw [Input.boundary,ite_eq_left (geo.room s.input.supported.valid)] at result
  obtain ⟨ap,_,_,last⟩ := result
  exact ⟨ap + Metadata.suffixBlocks s.input.config,continueDirect s.input s.index geo ready last⟩

theorem LogSafety.directKernel [BootWindow] (log : LogSafety (GF := GF) dt)
    (s : Selection machine dt pa fw hid) (fits : image.fits s.input.config = true)
    (geo : Geometry.Suitable s.input.config) (ready : DirectReady s.input.config) :
    ∃ n, s.input.kernelTo s.index image (directPoint (GF := GF) s.input s.index n)
      (directConfig s.input.config) directResume := by
  obtain ⟨n,run⟩ := log.directFlow s fits geo ready
  exact ⟨n,s.input.fromEntry s.index M0.Artifact.code.onBoard.toFindCode fits
    (s.input.headerMapped (.inl geo)) run⟩

theorem LogSafety.directReset [Reset.StubWindow] (log : LogSafety (GF := GF) dt)
    {a : Reset.Args} (s : Selection machine dt a.blob fw a.hid.toNat)
    (args : s.input.Stub s.index a) (fits : image.fits s.input.config = true)
    (geo : Geometry.Suitable s.input.config) (ready : DirectReady s.input.config) :
    ∃ n, s.input.resetEntry s.index a image (directPoint (GF := GF) s.input s.index n)
      (directConfig s.input.config) directResume := by
  obtain ⟨n,run⟩ := log.directFlow s fits geo ready
  exact ⟨n,s.input.resetOfFlow s.index a args M0.Artifact.code.onBoard.toFindCode fits run⟩

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``LogSafety.directKernel,``LogSafety.directReset,``LogSafety.directFlow,
      ``continueDirect,``activationSites,``Boot.KernelStart.Completed.installed,
      ``Boot.KernelStart.Completed.pending,``Boot.KernelStart.activate,
      ``Boot.KernelStart.Returned.installed,``Boot.KernelStart.Returned.pending,
      ``Boot.KernelStart.resumeCaller,``Boot.KernelResume.Return.valid,``Boot.KernelStart.flush,
      ``Boot.KernelResume.Switch.valid,``Boot.KernelResume.Switch.configured,``Input.resetOfFlow,``DirectMap.Check.pageRunAt,``DirectMap.Branch.validAt,
      ``DirectMap.Replace.validAt,``Boot.Install.finish,``Boot.Install.Finished.retainedFromEntry,
      ``DirectMap.Enter.runAt,``DirectMap.Enter.valid,``DirectMap.Enter.fromRequest] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"

end M0.FileChecks
