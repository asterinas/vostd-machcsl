import Verification.M0.Output
import Verification.M0.Replace
import M0.Runtime.Kspace.Table.Boot.Fetch
import M0.Runtime.Kspace.Table.Boot.Linear.Address
import M0.Runtime.Kspace.Pool.Transfer.Empty.Link

/-! The first insertion and all complete 1 GiB mappings as a continuation of the kernel-space
checkpoint. This file discharges code identity against the loaded ELF.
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
    ∃ (x : BitVec 32) (word : PAddr), DirectMap.PTE.Encode.ISA t.mem word ∧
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
the remaining complete 1 GiB requests and the entry checks for any smaller tail request. -/
theorem linearMap (cpu : CPU) (hc : Config (GF := GF) cfg)
    (p : Plan b) (ram : b.ram.Within machine.ram) (yes : Boot.active b)
    (write : Boot.Writable (Kspace.Refill.block b)) (enough : Boot.enough b = true)
    (post : Input.kspacePost image b s t r tree) (small : b.limit.toNat < 2^39) :
    let a := Kspace.Refill.block b
    ∃ (x : BitVec 32) (word : PAddr), DirectMap.PTE.Encode.ISA t.mem word ∧
      (windows image Runtime.Format.Console.program.rows ∗
      confCells cpu (DFrac.own 1) .Supervisor cfg ∗
      clockCells cpu ∗ pcIs cpu (Input.kspacePC b) ∗ Input.metadataToken b cpu ∗
      (t.own cpu ∗ Boot.remaining b real r a) ∗
      Binary.resumeAt (Input.metadataToken b cpu) cpu cfg (Boot.Linear.boundary b)
        iprop(∃ u : State, ⌜Boot.Linear.Reached image b t u r a x word⌝ ∗
          u.own cpu ∗ Boot.Linear.pages b real r a word) ⊢ wpLoop (GF := GF) cpu) := by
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
  have nextStep := Boot.Linear.reach (rsw := Pointer.bothDone.atLevel) (real := real) cpu hc
    Runtime.Format.Console.imageWithin p yes.1.1 ram mapped narrow isa image
    (Early.codeOK_subset image consoleCode.programCode.instructions (fun _ h => Boot.linearSites h))
  rw [token] at nextStep
  unfold Binary.resumeAt at nextStep
  iapply nextStep
  iframe Hloop Hc Hclk Hp HT Hrest HΦ

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``firstLeaf,``linearMap,``loop_instructions,``Boot.additionalSize,
      ``Boot.Linear.valid,``Boot.Linear.complete,``Boot.Linear.step,``Boot.Linear.leaf,``Boot.Linear.unused,
      ``Boot.Linear.Reached.address,``Boot.Linear.reach,``Boot.Linear.Reached.smaller,``Boot.Linear.Reached.finished,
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
