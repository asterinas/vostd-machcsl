import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Proof

/-! Induct on the number of same-level slots left to fill. All calls
execute the same instruction windows. After the final test the first
vacant slot is still available for a possible descent. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem run (small : Cursor.wide b.limit = false) (h : Ready img b s r a word i)
    (hi : i ≤ slots b) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg (pc b i)
      iprop(s.own cpu ∗ block (tailFrame b r a) 4096 (table b word i)) continuedRows (stop b)
      iprop(∃ z : State, ⌜Ready img b z r a word (slots b) ∧ savedBounds z = savedBounds s⌝ ∗
        z.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b))) := by
  generalize saved : savedBounds s = bounds
  generalize eq : slots b - i = n
  induction n generalizing i s with
  | zero =>
    have last : i = slots b := by omega
    subst i
    have path := Binary.done (phys := phys) (T := Tree.token (GF := GF) cpu b rsw)
      cpu cfg (stop b) iprop(s.own cpu ∗ block (tailFrame b r a) 4096 (table b word (slots b)))
    refine Replay.Program.embedTransition ?_ (List.nil_subset _)
    apply path.consequence .rfl
    iintro H
    iexists s
    iframe H
    ipureintro
    exact ⟨h,saved⟩
  | succ n ih =>
    have less : i < slots b := by omega
    have one := step (rsw := rsw) cpu hc image p cov ram small h less
    have path := one.bind
      (own := fun z : State => iprop(z.own cpu ∗ block (tailFrame b r a) 4096 (table b word (i+1))))
      (fun z ready => ih ready.1 less (ready.2.trans saved) (by omega))
    exact Replay.Program.embedTransition path fun _ hit => (List.mem_append.mp hit).elim id id

theorem valid (small : Cursor.wide b.limit = false) (h : Ready img b s r a word i)
    (hi : i ≤ slots b) :
    (contract (GF := GF) cpu img b s r a word i).Valid phys (Tree.token cpu b rsw) cpu cfg :=
  run cpu hc image p cov ram small h hi

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
