import Verification.M0.Output
import Verification.M0.Replace
import M0.Runtime.Kspace.Table.Boot.Fetch
import M0.Runtime.Kspace.Table.Boot.KernelStart.Descriptors
import M0.Runtime.Kspace.Table.Boot.KernelStart.Activate
import M0.Runtime.Kspace.Table.DirectMap.Forward.Boundary.Double.Link
import M0.Runtime.Kspace.Pool.Transfer.Empty.Link

/-! Continue the kernel-space checkpoint through the whole-GiB prefix
and every smaller leaf up to the limit. The ELF supplies all instructions.
The launch checkpoint already owns all the required instruction windows. -/
namespace M0.FileChecks
open MachCSL M0.Early M0.Mapped M0.Runtime M0.Artifact M0.Runtime.Allocation
open M0.Runtime.Metadata M0.Runtime.Metadata.Borrow FrameAllocator Kspace.Table
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 5600000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {b : BootConfig} {s t : State} {r : FreeRAM} {tree : Tree.Model} {real : BootImage}
    {cfg : MConf}

/-- Recover the page policy from the constructor on the vacant branch.
The occupied branch has a different continuation at the panic formatter. -/
theorem firstLeaf (cpu : CPU) (hc : Config (GF := GF) cfg)
    (p : Plan b) (ram : b.ram.Within machine.ram) (yes : Boot.active b)
    (write : Boot.Writable (Kspace.Refill.block b)) (enough : Boot.enough b = true)
    (post : Input.kspacePost image b s t r tree) (small : b.limit.toNat < 2^39) :
    let a := Kspace.Refill.block b
    ∃ (x : BitVec 32) (word : PAddr), DirectMap.PTE.Encode.ISA t.mem word b.harts ∧
      (windows image Boot.mappingRows ∗ confCells cpu (DFrac.own 1) .Supervisor cfg ∗
      clockCells cpu ∗ pcIs cpu (Input.kspacePC b) ∗ Input.metadataToken b cpu ∗
      (t.own cpu ∗ Boot.remaining b real r a) ∗
      Binary.resumeAt (Input.metadataToken b cpu) cpu cfg DirectMap.returnPC
        iprop(∃ u : State, ⌜Boot.FirstMapping image b t u r a x word⌝ ∗
          u.own cpu ∗ Boot.mappedPage b real r a word) ⊢ wpLoop (GF := GF) cpu) := by
  obtain ⟨pc,_,_,_,_,x,_,_,seen⟩ := constructedRoot p yes write enough post
  have narrow : Cursor.wide b.limit = false := by simp [Cursor.wide,Nat.not_le.mpr small]
  have token : Tree.token (GF := GF) cpu b Pointer.bothDone.atLevel =
        Input.metadataToken b cpu := (ite_eq_left yes.1).symm
  obtain ⟨word,isa⟩ := seen.isa p yes.1.1 narrow
  refine ⟨x,word,isa,?_⟩
  rw [pc,←token]
  exact Boot.mapFirst (rsw := Pointer.bothDone.atLevel) cpu hc Runtime.Format.Console.imageWithin
    p yes.1.1 ram seen enough narrow isa image replace_instructions

/-- Transfer the first installed leaf to the induction invariant and execute
all remaining full 1 GiB requests. An aligned end reaches the next cursor call.
After the descriptor loop releases its locks, the next cursor probes the kernel
subtree. With two cached pages it maps the kernel image and releases the lock. -/
theorem linearMap (cpu : CPU) (hc : Config (GF := GF) cfg)
    (p : Plan b) (ram : b.ram.Within machine.ram) (yes : Boot.active b)
    (write : Boot.Writable (Kspace.Refill.block b)) (enough : Boot.enough b = true)
    (post : Input.kspacePost image b s t r tree) (small : b.limit.toNat < 2^39)
    (backed : Boot.DescriptorMap.Backed b) :
    let a := Kspace.Refill.block b
    ∃ (x : BitVec 32) (word : PAddr), DirectMap.PTE.Encode.ISA t.mem word b.harts ∧
      (windows image Runtime.Format.Console.program.rows ∗
      confCells cpu (DFrac.own 1) .Supervisor cfg ∗
      clockCells cpu ∗ pcIs cpu (Input.kspacePC b) ∗ Input.metadataToken b cpu ∗
      (t.own cpu ∗ Boot.remaining b real r a) ∗
      Binary.resumeAt (Input.metadataToken b cpu) cpu cfg (Boot.KernelStart.referencePC b)
        iprop(∃ parent : PAddr, ∃ u : State, ⌜Boot.KernelStart.Reached image b t u r a x word parent⌝ ∗
          u.own cpu ∗ Boot.KernelStart.outputPages b real r a word parent) ⊢ wpLoop (GF := GF) cpu) := by
  obtain ⟨x,word,isa,first⟩ := firstLeaf (real := real) cpu hc p ram yes write enough post small
  have narrow : Cursor.wide b.limit = false := by simp [Cursor.wide,Nat.not_le.mpr small]
  refine ⟨x,word,isa,?_⟩
  unfold Binary.resumeAt at first ⊢
  iintro ⟨Hw,Hc,Hclk,Hp,HT,Hown,HΦ⟩
  icases Boot.fetch image $$ Hw with ⟨Hfirst,Hloop⟩
  iapply first
  iframe Hfirst Hc Hclk Hp HT Hown
  iintro Hc Hclk Hp HT ⟨%u,%mapped,Hrest⟩
  have token : Tree.token (GF := GF) cpu b Pointer.bothDone.atLevel =
        Input.metadataToken b cpu := (ite_eq_left yes.1).symm
  have nextStep := Boot.KernelStart.mapImage (rsw := Pointer.bothDone.atLevel) (real := real) cpu hc
    Runtime.Format.Console.imageWithin p yes.1.1 ram kspaceImage.table mapped narrow isa backed image
    (Early.codeOK_subset image consoleCode.programCode.instructions (fun _ h => Boot.allSites h))
  rw [token] at nextStep
  unfold Binary.resumeAt at nextStep
  iapply nextStep
  iframe Hloop Hc Hclk Hp HT Hrest HΦ

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``firstLeaf,``linearMap,``Boot.KernelStart.Reached.prepareSatp,``loop_instructions,``Boot.additionalSize,
      ``Boot.KernelStart.mapImage,``Boot.KernelStart.decoded,``Boot.KernelStart.entryValue,
      ``Boot.Install.Series.Valid.decode,``Boot.Install.Series.Valid.resolveBase,
      ``Boot.KernelStart.Reached.descriptorLookup,``Boot.KernelStart.Reached.pointers,``Boot.KernelStart.Reached.resolve,
      ``Boot.KernelStart.Reached.done,``Boot.KernelStart.Reached.more,``Boot.KernelStart.Reached.short,
      ``Boot.KernelStart.Reached.refLookup,``Boot.KernelStart.Reached.refReady,
      ``Boot.KernelStart.SatpReady.refs,``Boot.KernelStart.Reached.published,``Boot.KernelExit.complete,``Boot.KernelExit.Released.returnAddress,
      ``Boot.KernelExit.Released.count,``Boot.KernelOnce.valid,``Boot.KernelResume.valid,
      ``Boot.KernelMap.unlock,``Boot.KernelMap.enterBatch,``Boot.KernelMap.batchSize,
      ``Boot.KernelStart.invoke,``Boot.KernelStart.Invoked.kernel,``Boot.KernelStart.Checked.request,
      ``Boot.KernelMap.build,``Boot.KernelMap.Mapping.args,``Boot.KernelMap.first,
      ``Boot.DescriptorMap.run,``Boot.DescriptorMap.mapBatch,``Boot.DescriptorMap.Applied.position,
      ``Boot.DescriptorMap.Applied.resources,``Boot.DescriptorMap.Applied.again,
      ``Boot.DescriptorMap.verify,``Boot.DescriptorMap.Drop.cleanup,``Boot.DescriptorMap.Drop.release,
      ``Boot.DescriptorMap.Result.more,``Boot.DescriptorMap.Result.done,``Boot.DescriptorMap.Drop.Cleaned.facts,
      ``Boot.DescriptorMap.Chain.verify,``Boot.DescriptorMap.Chain.run,``Boot.DescriptorMap.Chain.step,
      ``Boot.DescriptorMap.Chain.Eligible.geometry,``Boot.DescriptorMap.Chain.Eligible.why,
      ``Boot.DescriptorMap.Chain.Finished.done,``Boot.DescriptorMap.Chain.release,
      ``Boot.DescriptorMap.Regions.runTable,``Boot.DescriptorMap.Regions.runKernel,
      ``Boot.DescriptorMap.Regions.kernelLevel,``DirectMap.Forward.Boundary.Double.valid,
      ``DirectMap.Release.Branch.Many.runAll,``Boot.DescriptorMap.contents,``Boot.DescriptorMap.progress,
      ``Boot.Install.Series.valid,``Boot.Install.Series.slotValue,``Boot.DescriptorMap.Descend.run,
      ``Boot.Install.Leaf.valid,``Boot.Install.Leaf.restore,``Boot.Install.Leaf.Post.count,
      ``DirectMap.Forward.Advance.valid,``DirectMap.Forward.Boundary.valid,
      ``Boot.DescriptorMap.Request.progress,``Boot.DescriptorMap.Allocate.finish,
      ``Cursor.New.Locked.valid,``Cursor.Dfs.Clear.valid,``Largest.valid,``Largest.Next.valid,
      ``Boot.boundarySize,``Boot.allSites,``Boot.Linear.advance,``Boot.Linear.follow,``Boot.Linear.request,
      ``Boot.Linear.Fill.toChild,``Boot.Linear.Fill.Selected.fields,``Boot.Linear.Fill.Selected.mapping,
      ``Boot.Linear.Fill.descriptorIndices,``Cursor.Find.shared,``Cursor.Find.Lookup.atSlot,
      ``Boot.Linear.Fill.toLookup,``Boot.Linear.Fill.AtLookup.fields,``Boot.Linear.Fill.AtLookup.mapping,
      ``Boot.Linear.Fill.Complete.request,``Boot.Linear.Fill.Complete.next,``Boot.Linear.Fill.descriptorRange,
      ``Boot.captureSegment,``Cursor.New.runAt,``Boot.Linear.Fill.toDescriptors,``Boot.Linear.Fill.Complete.account,``Boot.Linear.Fill.finishCursor,
      ``Boot.Linear.Fill.dropTail,``Boot.Linear.Fill.releaseTail,``Boot.Linear.Fill.resume,
      ``DirectMap.Release.Branch.valid,``DirectMap.Release.Branch.Base.run,``DirectMap.Release.Branch.descend,
      ``Boot.Linear.Fill.advance,``Boot.Linear.Fill.valid,``Boot.Linear.Fill.step,
      ``Boot.Linear.Fill.visit,``Boot.Linear.Fill.back,``Boot.Linear.Fill.take,``Boot.Linear.Fill.lower,
      ``Boot.Linear.Fill.Final.complete,``Boot.Linear.Fill.Final.mixed,``Boot.Linear.Fill.Final.aligned,
      ``Boot.Linear.Fill.Final.mapped,``Boot.Linear.Fill.Final.missing,``Boot.Linear.Fill.Final.account,
      ``Boot.Linear.Fill.publish,``Boot.Linear.Fill.Published.fields,``Boot.Linear.Fill.descend,
      ``Boot.Linear.Fill.childRun,``Boot.Linear.Fill.childReturn,``Boot.Linear.Fill.childAll,
      ``Boot.Linear.Fill.childLoop,``Boot.Linear.Fill.childPageSlot,``Boot.Linear.Fill.views,
      ``Boot.Linear.SecondTrace.fields,``Boot.Linear.Fill.claim,``Boot.Linear.Fill.Taken.prepare,
      ``Boot.Linear.Continued.cursor,``Boot.Linear.TailState.insert,
      ``DirectMap.Enter.validFor,``Boot.Linear.toNext,``Boot.Linear.ReadyNext.fields,``DirectMap.Next.valid,``DirectMap.Empty.valid,
      ``DirectMap.Resume.valid,``DirectMap.Check.atLevel,``DirectMap.Down.validAt,``DirectMap.Replace.validLevel,
      ``Boot.Install.Insert.valid,``Boot.Linear.writeMedium,``Boot.Linear.writeBase,``Boot.Linear.writeTail,
      ``Boot.Linear.toPartial,``Boot.Linear.second,``Boot.Linear.reattach,``Boot.Linear.afterSecond,
      ``Boot.Linear.tailLeaf,``Boot.Linear.Reattached.nested,``Boot.Linear.Advanced.tailAddress,
      ``Boot.Linear.exitTail,``Boot.Linear.tailReturn,``Boot.Linear.Resumed.state,``Boot.Linear.tailIndex,
      ``DirectMap.Forward.Inside.valid,``Boot.Linear.moveTail,``Boot.Linear.Moved.fields,
      ``Boot.Linear.continueTail,``Boot.Linear.Continued.bounds,``Boot.Linear.Continued.next,
      ``Boot.Linear.Advanced.decision,``Boot.Linear.Continued.size,``Boot.Linear.selectSmaller,
      ``Boot.Linear.Continued.finished,``Boot.Install.advanceAlignedAt,``Boot.Install.Insert.returns,
      ``Boot.Linear.Advanced.mapped,``Boot.Linear.Advanced.missing,``Boot.Linear.mappedEnd_le,
      ``Boot.Linear.toCache,``Boot.Linear.AtCache.fields,
      ``Boot.Linear.Reached.gp,``Boot.Linear.Reached.localPages,``Boot.Linear.toHit,
      ``Boot.Linear.AtReturn.pick,``Boot.Linear.toClaim,``Boot.Linear.Encoded.input,
      ``Boot.Linear.extendedSlot,``Boot.Linear.toStore,``Boot.Linear.Stored.linked,
      ``Boot.Linear.attach,``Boot.Linear.attachSize,``Boot.Linear.Attached.fields,``Boot.Linear.Attached.inventory,
      ``Boot.Linear.Encoded.back,``AllocEntry.Install.validAt,``Boot.attachSites,
      ``Boot.Linear.toReturn,``DirectMap.Release.valid,``DirectMap.Release.Enter.valid,
      ``DirectMap.Release.Scan.valid,``DirectMap.Release.Finish.valid,
      ``Boot.Linear.allocate,``Boot.Linear.Allocating.args,``Boot.Linear.Reached.constants,
      ``Boot.Linear.Advanced.aligned,``Boot.Linear.Advanced.partialPage,``Boot.Linear.Requested.fields,
      ``DirectMap.Down.valid,``DirectMap.Drop.valid,``DirectMap.Vacancy.valid,``AllocEntry.decision,
      ``Boot.Linear.valid,``Boot.Linear.complete,``Boot.Linear.step,``Boot.Linear.leaf,``Boot.Linear.unused,
      ``Boot.Linear.Advanced.address,``Boot.Linear.Reached.address,``Boot.Linear.reach,``Boot.Linear.Reached.smaller,``Boot.Linear.Reached.finished,
      ``Boot.Linear.Done.tail,``Boot.FirstMapping.linear,``Boot.Linear.atLeastTwo,
      ``Boot.Inspected.isa,``Boot.allocatorISA,``Boot.fetch,
      ``Boot.FirstMapping.cursor,``Cursor.New.Return.Positioned.afterInvoke,
      ``DirectMap.Invoke.Next.Post.metadata,``DirectMap.Invoke.Next.Post.isa,
      ``DirectMap.Invoke.Next.valid,``DirectMap.Invoke.Next.Post.linear,``DirectMap.Invoke.Next.Post.aligned,
      ``DirectMap.Choose.valid,``DirectMap.Page.fits_iff,``DirectMap.largest_maximal,
      ``DirectMap.Loop.valid,``DirectMap.Loop.Sent.progress,``Boot.mapFirst,``Boot.FirstMapping.fields,``Boot.AtForward.fields,
      ``Boot.toForward,``DirectMap.Tail.valid,``DirectMap.Forward.valid,``Boot.replaced,
      ``Boot.mappingSites,``Boot.splitSize,``Boot.publish,``Boot.Published.fields,``Boot.leafWord,
      ``Boot.Install.valid,``Boot.AtEncoder.fields,``Boot.installLeaf,``DirectMap.Replace.valid,
      ``DirectMap.PTE.Vacant.valid,``DirectMap.PTE.Setup.valid,``DirectMap.PTE.Count.valid,
      ``DirectMap.PTE.Item.valid,``DirectMap.PTE.Address.valid,``DirectMap.PTE.Write.valid,
      ``DirectMap.PTE.Return.valid,``DirectMap.Replace.Return.valid,``Kspace.Pool.Transfer.Empty.valid,
      ``table_replace_symbols,``replace_size,``replace_instructions] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"

end M0.FileChecks
