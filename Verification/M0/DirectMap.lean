import Verification.M0.FirstLeaf
import M0.Runtime.Kspace.Table.Boot.SecondEnter

/-! Extend the ordinary startup route through the first direct-map store
and the checks on the next request. Both launch modes use the same live execution.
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

/-- The first leaf and the cursor are live. The second request has passed
the entry checks, before looking up the next PTE. -/
def directPoint (n : Nat) : Checkpoint GF where
  pc := DirectMap.Enter.exitPC
  state f real rest :=
    let b := i.config
    let a := Kspace.Refill.block b
    iprop(∃ out t pool tree x word u, ⌜i.descriptorHistory k image n f real out ∧
      Input.kspacePost image b out t pool tree ∧ DirectMap.PTE.Encode.ISA t.mem word ∧
      Boot.SecondCheck image b t u pool a x word⌝ ∗
      u.own (i.hart k) ∗ bytesPointsTo (KA.bootL3+0xff8) 8 (DFrac.own 1) 0 ∗
      Boot.mappedPage b real pool a word ∗ windows image Runtime.Format.Console.program.rows ∗
      i.tailFrame k image f rest)

abbrev directResume : Input.KernelResume GF :=
  Binary.resumeAt (Input.metadataToken i.config (i.hart k))

theorem continueDirect [BootWindow] {n : Nat} (geo : Geometry.Suitable i.config)
    (ready : DirectReady i.config)
    (prev : i.Flow k image (i.descriptorPoint k image n) Input.logConfig
      (directResume (GF := GF) i k)) :
    i.Flow k image (directPoint (GF := GF) i k n) Input.logConfig (directResume i k) := by
  intro s firmware extra
  have cfg : Config (GF := GF) (Input.logConfig s.regs) :=
    Sbi.post_config (Input.Firmware.config i k s) (s.ready.postReady _) _
  have before := prev s firmware extra
  dsimp only [directPoint,Input.descriptorPoint,directResume] at before ⊢
  unfold Binary.resumeAt at before ⊢
  iintro HΦ
  iapply before
  iintro Hc Hclk Hp HT ⟨%out,%t,%pool,%tree,%facts,Ht,Hpool,#Hw,Htail⟩
  obtain ⟨history,post⟩ := facts
  obtain ⟨x,word,isa,call⟩ := secondRequest (real := i.initial image firmware) (i.hart k) cfg
    (i.plan geo) i.supported.bank ready.active ready.writable ready.enough post ready.small
  unfold Binary.resumeAt at call
  have poolEq := show i.kspacePool (GF := GF) (i.initial image firmware) pool tree =
      iprop(bytesPointsTo (KA.bootL3+0xff8) 8 (DFrac.own 1) 0 ∗
        Boot.remaining i.config (i.initial image firmware) pool (Kspace.Refill.block i.config)) by
    rw [Input.kspacePool,ite_eq_left ready.active,Boot.resources,ite_eq_left ready.writable]
  rw [poolEq]
  icases Hpool with ⟨Hslot,Hrest⟩
  iapply call
  iframe Hw Hc Hclk Hp HT Ht Hrest
  iintro Hc Hclk Hp HT ⟨%v,%sent,Hv,Hpages⟩
  have narrow : Cursor.wide i.config.limit = false := by
    simp [Cursor.wide,Nat.not_le.mpr ready.small]
  have enter := Boot.secondCheck (real := i.initial image firmware) (i.hart k) cfg
    Runtime.Format.Console.imageWithin (Input.metadataAccess i.config (i.hart k) cfg)
    sent (i.plan geo) ready.active.1.1 narrow isa image
    (Early.codeOK_subset image consoleCode.programCode.instructions (fun _ h => Boot.enterSites h))
  icases Replay.Program.subsetWindows image (xs := DirectMap.Enter.rows)
    (ys := Runtime.Format.Console.program.rows) (fun _ h => Boot.enterSites h) $$ Hw with Henter
  unfold Binary.resumeAt at enter
  iapply enter
  iframe Henter Hc Hclk Hp HT Hv Hpages
  iintro Hc Hclk Hp HT ⟨%u,%mapped,Hu,Hpages⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists out,t,pool,tree,x,word,u
  isplit
  · ipureintro
    exact ⟨history,post,isa,mapped⟩
  iframe Hu Hslot Hpages Hw Htail

end

theorem LogSafety.directFlow [BootWindow] (log : LogSafety (GF := GF) dt)
    (s : Selection machine dt pa fw hid) (fits : image.fits s.input.config = true)
    (geo : Geometry.Suitable s.input.config) (ready : DirectReady s.input.config) :
    ∃ n, s.input.Flow s.index image (directPoint (GF := GF) s.input s.index n) Input.logConfig
      (directResume s.input s.index) := by
  have result := log.run s fits (.inl geo)
  rw [Input.boundary,ite_eq_left (geo.room s.input.supported.valid)] at result
  obtain ⟨ap,_,_,last⟩ := result
  exact ⟨ap + Metadata.suffixBlocks s.input.config,continueDirect s.input s.index geo ready last⟩

theorem LogSafety.directKernel [BootWindow] (log : LogSafety (GF := GF) dt)
    (s : Selection machine dt pa fw hid) (fits : image.fits s.input.config = true)
    (geo : Geometry.Suitable s.input.config) (ready : DirectReady s.input.config) :
    ∃ n, s.input.kernelTo s.index image (directPoint (GF := GF) s.input s.index n)
      Input.logConfig (directResume s.input s.index) := by
  obtain ⟨n,run⟩ := log.directFlow s fits geo ready
  exact ⟨n,s.input.fromEntry s.index M0.Artifact.code.onBoard.toFindCode fits
    (s.input.headerMapped (.inl geo)) run⟩

theorem LogSafety.directReset [Reset.StubWindow] (log : LogSafety (GF := GF) dt)
    {a : Reset.Args} (s : Selection machine dt a.blob fw a.hid.toNat)
    (args : s.input.Stub s.index a) (fits : image.fits s.input.config = true)
    (geo : Geometry.Suitable s.input.config) (ready : DirectReady s.input.config) :
    ∃ n, s.input.resetEntry s.index a image (directPoint (GF := GF) s.input s.index n)
      Input.logConfig (directResume s.input s.index) := by
  obtain ⟨n,run⟩ := log.directFlow s fits geo ready
  exact ⟨n,s.input.resetOfFlow s.index a args M0.Artifact.code.onBoard.toFindCode fits run⟩

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``LogSafety.directKernel,``LogSafety.directReset,``LogSafety.directFlow,
      ``continueDirect,``Input.resetOfFlow,``Boot.secondCheck,``Boot.SecondCheck.fields,
      ``DirectMap.Enter.valid,``DirectMap.Enter.fromRequest] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"

end M0.FileChecks
