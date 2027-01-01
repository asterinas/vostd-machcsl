import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Again
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Rows

/-! Both successful descent paths join at the guard save for the DFS.
The final table stays blank, and the optional extra table carries
precisely one installed child pointer. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {i d : Nat} {xs : List PAddr}

open Linear.Fill
variable {r : FreeRAM} {real : BootImage}

theorem secondIncluded : secondRows ⊆ finishRows := by
  intro row hit
  rcases List.mem_append.mp hit with hit|hit
  · exact (List.mem_append.mp hit).elim (fun h => inheritIncluded h) (fun h => allocateIncluded h)
  exact transferIncluded hit

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem finish (elf : Kspace.Next.ImageOK img) (small : Cursor.wide b.limit = false)
    (h : Probed img b s t r a x word) (out : Allocated img b t v r a word) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Child.afterPC
      iprop(v.own cpu ∗ block (child b r a) 4096 (fun _ => 0) ∗ real.pool (rest b r a).free)
      finishRows Cursor.Lock.savePC
      iprop(∃ z : State, ⌜Locked img b t z r a word⌝ ∗ z.own cpu ∗
        block (guardPage b r a) 4096 (fun _ => 0) ∗ residual b real r a) := by
  obtain ⟨xs,pair⟩ := out.pairAt
  have stage := (firstStage (rsw := rsw) cpu hc image p cov ram small h out).frame
    (real.pool (rest b r a).free)
  cases eq : deeper b with
  | false =>
    rw [eq] at stage
    apply Binary.path.consequence (Replay.Program.embedTransition stage (fun _ hit => transferIncluded hit))
    · iintro ⟨Hv,Hpage,Hpool⟩
      iframe Hv Hpage Hpool
    rw [guardPage,residual,eq,(afterOne pair eq).2.2]
    simp only [Bool.false_eq_true,ite_false]
    iintro ⟨⟨%z,%first,Hz,Hpage⟩,Hpool⟩
    iexists z
    iframe Hz Hpage Hpool
    ipureintro
    exact stopped h p cov small pair first eq
  | true =>
    rw [eq] at stage
    have first : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Cursor.Child.afterPC
        iprop(v.own cpu ∗ block (child b r a) 4096 (fun _ => 0) ∗ real.pool (rest b r a).free)
        transferRows Cursor.Child.savePC
        iprop(∃ u : State, ⌜First img b t u r a word⌝ ∗ u.own cpu ∗
          block (child b r a) 4096 (fun _ => 0) ∗ real.pool (rest b r a).free) := by
      apply stage.consequence
      · iintro ⟨Hv,Hpage,Hpool⟩
        iframe Hv Hpage Hpool
      iintro ⟨⟨%z,%first,Hz,Hpage⟩,Hpool⟩
      iexists z
      iframe Hz Hpage Hpool
      ipureintro
      exact first
    refine Replay.Program.embedTransition (xs := transferRows ++ secondRows) ?_
      (fun _ hit => (List.mem_append.mp hit).elim (fun h => transferIncluded h) (fun h => secondIncluded h))
    apply first.bind (own := fun u : State => iprop(u.own cpu ∗
      block (child b r a) 4096 (fun _ => 0) ∗ real.pool (rest b r a).free))
    intro u prior
    have gp := (h.resources p cov small).2.1
    have path := secondStage (rsw := rsw) (real := real) cpu hc image p cov ram elf gp prior eq pair
    apply path.consequence .rfl
    rw [guardPage,residual,eq]
    simp only [ite_true]
    iintro ⟨%z,%last,Hz,Hpage,Hinner,Hpool⟩
    iexists z
    iframe Hz Hpage Hinner Hpool
    ipureintro
    exact descended h p cov small pair prior last eq

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
