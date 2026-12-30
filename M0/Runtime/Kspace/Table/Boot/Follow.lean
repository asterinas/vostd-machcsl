import M0.Runtime.Kspace.Table.Boot.Inspect

/-! Invoke the cursor only when every requested root entry has
been installed. The shorter allocator traces keep their own exits. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Iris.BI Iris.ProofMode
open Cursor.Dfs

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32} {real : BootImage}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
    (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
include hc image p cov ram

def followRows := remainingRows ++ (directRows ++ (Cursor.Dfs.Root.rows ++
  (Cursor.Approach.finishRows ++ (DirectMap.allRows ++ DirectMap.Initial.rows))))

def target (b : BootConfig) :=
  if enough b then boundaryPC b else nextPC b

def Advanced (img : Image) (b : BootConfig) (s t : State) (r : FreeRAM) (a : PAddr) (x : BitVec 32) :=
  if enough b then Inspected img b t r a x else Stopped img b s t r a x

/-- Compose the cursor only on the successful constructor branch.
Every shorter trace keeps its exact stop PC and resources. -/
theorem follow (prev : Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator
    iprop(s.own cpu ∗ used real r a) remainingRows (nextPC b)
    iprop(∃ u : State, ⌜Progress img b s u r a x⌝ ∗ u.own cpu ∗ remaining b real r a)) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator iprop(s.own cpu ∗ used real r a)
      followRows (target b)
      iprop(∃ t : State, ⌜Advanced img b s t r a x⌝ ∗ t.own cpu ∗ remaining b real r a) := by
  unfold Advanced target
  by_cases yes : enough b = true
  · simp only [ite_eq_left yes]
    simp only [nextPC,Progress,ite_eq_left yes] at prev
    apply prev.bind (own := fun t : State => iprop(t.own cpu ∗ remaining b real r a))
    intro t done
    apply (advanceCursor (rsw := rsw) cpu hc image p cov ram done yes).bind
      (own := fun t : State => iprop(t.own cpu ∗ remaining b real r a))
    intro u locked
    apply (scan (rsw := rsw) cpu hc image p cov ram locked yes).bind
      (own := fun t : State => iprop(t.own cpu ∗ remaining b real r a))
    intro v walked
    apply (toCopy (rsw := rsw) cpu hc image p cov walked).bind
      (own := fun t : State => iprop(t.own cpu ∗ remaining b real r a))
    intro w prepared
    apply (toMap (rsw := rsw) cpu hc image p cov ram prepared).bind
      (own := fun t : State => iprop(t.own cpu ∗ remaining b real r a))
    intro m atMap
    exact inspect (rsw := rsw) cpu hc image p cov ram atMap yes
  simp only [Progress,ite_eq_right yes] at prev
  simp only [ite_eq_right yes]
  exact Replay.Program.embedTransition prev (List.subset_append_left ..)

end M0.Runtime.Kspace.Table.Boot
