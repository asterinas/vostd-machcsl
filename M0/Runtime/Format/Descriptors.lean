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

variable [platform : Board] [BootWindow] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (k : Fin i.config.harts)
    {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- The earlier log and descriptor history is unchanged by later page-table calls. -/
def descriptorHistory (img : Image) (n : Nat) (f : RegFile) (real : BootImage) (out : State) : Prop :=
  ∃ r xs m w u ys q, Origin img i.config (i.tailStart k img f) n r xs m ∧
      Console.RangeResult i.config r (Console.childBytes r w xs) u ys ∧
      Console.Unlock.Post i.config ys m q (release m) ∧
      Metadata.Descriptor.Resume i.config (frame q ys (release m)) ∧
      descriptorPost i.config real (frame q ys (release m)) out

def descriptorPoint (img : Image) (n : Nat) : Checkpoint GF where
  pc := kspacePC i.config
  state f real rest := iprop%
    ∃ out t pool tree, ⌜i.descriptorHistory k img n f real out ∧
      kspacePost img i.config out t pool tree⌝ ∗
      t.own (i.hart k) ∗ i.kspacePool real pool tree ∗
      windows img Console.program.rows ∗ i.tailFrame k img f rest

variable {img : Image} {n : Nat}

omit [BootWindow] [CurCtx] in
private theorem postWindows (img : Image) {rows : Switch.Code}
    (sub : rows ⊆ Early.code Console.Unlock.sites ++ (Console.throughBorrow ++ Console.inventoryCode)) :
    windows (GF := GF) img Console.program.rows ⊢ windows img rows :=
  Replay.Program.subsetWindows img (fun _ h => Console.postRows (sub h))

/-- The only extra fact about the log entry needed to map the image.
The early caller supplies it for the same frame that reaches the formatter. -/
def logOffset (img : Image) (n : Nat) (f : RegFile) : Prop :=
  ∀ {r xs m}, Origin img i.config (i.tailStart k img f) n r xs m →
    Report.Word (frame r xs m).mem KernelFields.offsetPA 8 KA.linked.offset

theorem toDescriptors (s : i.Firmware k GF) (offset : i.logOffset k img n s.regs)
    (code : Console.Linked img) (alloc : Kspace.ImageOK img)
    (fits : img.fits i.config = true) (geo : Geometry.Suitable i.config)
    (clear : tablesClear img = true)
    {real : BootImage} (loaded : img.Loaded real) (extra : IProp GF) :
    let cpu := i.hart k
    let f := s.regs
    let rest := iprop(s.resource ∗ extra)
    let c := Sbi.post (afterService f) requestPC
    Binary.resumeAt (metadataToken i.config cpu) cpu c (kspacePC i.config) ((i.descriptorPoint k img n).state f real rest) ⊢
    resumeAt cpu c Console.loggedPC ((i.loggedPoint k img n).state f real rest) := by
  let cpu := i.hart k
  let f := s.regs
  have cfg := Sbi.post_config (Firmware.config i k s) (s.ready.postReady _) requestPC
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
    (i.scanCursors geo code.programCode) (i.remainingAbove geo) (i.scanSpare geo code.programCode)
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
  have cache (all : mappedAll i.config) : Kspace.Cache.Live img i.config z.mem := by
    have run := done
    unfold descriptorPost at run
    rw [(i.descriptorAll geo).mpr all.1] at run
    have live := Kspace.Cache.Live.release initial.cache initial.post.report.published.2.1 released
    exact live.metadata (i.plan geo) all ready.gp run submitted
  have kernel (all : mappedAll i.config) : KernelFields.Seed out := by
    have run := done
    unfold descriptorPost at run
    rw [(i.descriptorAll geo).mpr all.1] at run
    exact KernelFields.Seed.fromLog (i.plan geo) (offset initial) released ready run
  have account := i.toKspace (i.logSession k s code) alloc (i.plan geo) submitted real cache kernel
  unfold Binary.resumeAt at account
  icases Hrest with ⟨HF,Hextra⟩
  iapply account
  iframe Hw Hc Hclk Hp HT Hz Hscan Htrap HF
  iintro Hc Hclk Hp HT ⟨%t,%reached,Ht,Hscan,Htrap,HF⟩
  iapply HΦ $$ Hc Hclk Hp HT
  iexists out, t, pool, tree
  isplit
  · ipureintro
    exact ⟨⟨r,xs,m,w,u,ys,Console.Unlock.regs (Console.finalRegs r w xs u v) ys,
      initial,range,released,ready.resume,done⟩,reached⟩
  iframe Ht Hscan Hw Hbase Hchosen Hfind Hcells Hroot Htrap HF Hextra

end M0.Runtime.Input
