import Verification.M0.Output
import Verification.M0.Replace
import M0.Runtime.Kspace.Table.Boot.MappingCode
import M0.Runtime.Kspace.Pool.Transfer.Empty.Link

/-! The first leaf insertion as a continuation of the kernel-space
checkpoint. This file discharges code identity against the loaded ELF.
The caller provides the corresponding read-only instruction windows. -/
namespace M0.FileChecks
open MachCSL M0.Early M0.Mapped M0.Runtime M0.Artifact M0.Runtime.Allocation
open M0.Runtime.Metadata M0.Runtime.Metadata.Borrow FrameAllocator Kspace.Table
open Iris Iris.BI

set_option maxRecDepth 65536
set_option maxHeartbeats 5600000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {b : BootConfig} {s t : State} {r : FreeRAM} {tree : Tree.Model} {real : BootImage}
    {cfg : MConf} {word : PAddr}

/-- Continue the vacant branch given the ISA cells at the replacement call.
The occupied branch has a different continuation at the panic formatter. -/
theorem firstLeaf (cpu : CPU) (hc : Config (GF := GF) cfg)
    (p : Plan b) (ram : b.ram.Within machine.ram) (yes : Boot.active b)
    (write : Boot.Writable (Kspace.Refill.block b)) (enough : Boot.enough b = true)
    (post : Input.kspacePost image b s t r tree) (small : b.limit.toNat < 2^39)
    (isa : DirectMap.PTE.Encode.ISA t.mem word) :
    let a := Kspace.Refill.block b
    ∃ x : BitVec 32,
      windows image Boot.mappingRows ∗ confCells cpu (DFrac.own 1) .Supervisor cfg ∗
      clockCells cpu ∗ pcIs cpu (Input.kspacePC b) ∗ Input.metadataToken b cpu ∗
      (t.own cpu ∗ Boot.remaining b real r a) ∗
      Binary.resumeAt (Input.metadataToken b cpu) cpu cfg DirectMap.returnPC
        iprop(∃ u : State, ⌜Boot.FirstMapping image b t u r a x word⌝ ∗
          u.own cpu ∗ Boot.mappedPage b real r a word) ⊢ wpLoop (GF := GF) cpu := by
  obtain ⟨pc,_,_,_,_,x,_,_,seen⟩ := constructedRoot p yes write enough post
  have narrow : Cursor.wide b.limit = false := by simp [Cursor.wide,Nat.not_le.mpr small]
  have token : Tree.token (GF := GF) cpu b Pointer.bothDone.atLevel =
        Input.metadataToken b cpu := (ite_eq_left yes.1).symm
  refine ⟨x,?_⟩
  rw [pc,←token]
  exact Boot.mapFirst (rsw := Pointer.bothDone.atLevel) cpu hc Runtime.Format.Console.imageWithin
    p yes.1.1 ram seen enough narrow isa image replace_instructions

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``firstLeaf,``Boot.mapFirst,``Boot.FirstMapping.fields,``Boot.AtForward.fields,
      ``Boot.toForward,``DirectMap.Tail.valid,``DirectMap.Forward.valid,``Boot.replaced,
      ``Boot.mappingWindows,``Boot.splitSize,``Boot.publish,``Boot.Published.fields,``Boot.leafWord,
      ``Boot.prepareLeaf,``Boot.AtEncoder.fields,``Boot.encodeLeaf,``DirectMap.Replace.valid,
      ``DirectMap.PTE.Vacant.valid,``DirectMap.PTE.Setup.valid,``DirectMap.PTE.Count.valid,
      ``DirectMap.PTE.Item.valid,``DirectMap.PTE.Address.valid,``DirectMap.PTE.Write.valid,
      ``DirectMap.PTE.Return.valid,``DirectMap.Replace.Return.valid,``Kspace.Pool.Transfer.Empty.valid,
      ``table_replace_symbols,``replace_size,``replaceCode] do
    let extra := (← Lean.collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added dependencies {extra}"

end M0.FileChecks
