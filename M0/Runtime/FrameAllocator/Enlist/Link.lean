import M0.Code.Advance
import M0.Runtime.FrameAllocator.Enlist.Proof
import M0.Runtime.Metadata.Fill.Write

/-! Retry the inlined compare-exchange, then perform all stores through
the descriptor page table. The direct map is only used to fetch code. -/
namespace M0.Runtime.FrameAllocator.Enlist
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare
open Metadata Metadata.Borrow Allocation
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 2700000

variable {b : BootConfig} {s t : State} {lo : PAddr} {k : Nat}

theorem ready (p : Plan b) (out : Insert.Post s t lo k) (f : Slot.Frame b lo)
    (cell : Slot.Cell b s.mem lo) : Ready b t lo k := by
  obtain ⟨_,save,scratch⟩ := out.trace
  exact ⟨f,(cell.keep save (f.below p)).keep scratch (f.below p),out.cursor,
    out.addr,out.unused,out.order⟩

theorem Post.keep {a n x} (out : Post b s t lo k) (p : Plan b)
    (f : Slot.Frame b lo) (old : Report.Word s.mem a n x)
    (below : a.toNat + n ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Report.Word t.mem a n x :=
  out.writes.keep old (.inr (Nat.le_trans below (f.afterDataAt p 0 (by decide))))

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2}

theorem path (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Ready b s lo k) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu) rows exitPC
      ((done b s lo k).own cpu) := by
  have access := Tree.access cpu hc b rsw
  have dyn := Slot.dynamic (rsw := rsw) cpu hc p cov ram h.frame
  have ref := dyn 5 (by decide)
  have claim := loop.machine (s := s) cpu hc access ref h.addr h.unused h.cell.unused
  have setup := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (prepareRun (claimed b s lo))
  let q := prepared (claimed b s lo)
  let u := write b lo 0 0 q
  let v := write b lo 1 0 u
  let w := write b lo 2 (BitVec.ofNat 64 k) v
  have left := Fill.store cpu hc access (s := q) (dyn 0 (by decide)) firstPC first
    9 0 0 0 (h.address 0 0) rfl ((h.cell.side.has 0).put _ _ _)
  have right := Fill.store cpu hc access (s := u) (dyn 1 (by decide)) (rv_next% firstPC [1]) second
    9 0 8 0 (h.address 1 8) rfl (((h.cell.side.has 1).put _ _ _).put _ _ _)
  have rank := Fill.store cpu hc access (s := v) (dyn 2 (by decide)) (rv_next% firstPC [2]) order
    9 18 16 (BitVec.ofNat 64 k) (h.address 2 16) h.order
    ((((h.cell.side.has 2).put _ _ _).put _ _ _).put _ _ _)
  have data := Fill.store cpu hc access (s := w) (dyn 6 (by decide)) (rv_next% firstPC [3]) vtable
    9 10 48 table (h.address 6 48) rfl
    ((((h.cell.vtable.put _ _ _).put _ _ _).put _ _ _).put _ _ _)
  have code := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (flagRun (linked b s lo k))
  let y := (linked b s lo k).set 10 (-2)
  have slot : Has s.mem (Slot.pa b lo 5) 8 := ⟨_,h.cell.unused⟩
  have count := Fill.store cpu hc access (s := y) ref (rv_next% flagPC [1]) publish
    9 10 40 (-2) (h.address 5 40) rfl
    (((((slot.put _ _ _).put _ _ _).put _ _ _).put _ _ _).put _ _ _)
  have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (lastRun (write b lo 5 (-2) y))
  have stores := ((left.append right).append rank).append data
  exact ((((claim.append setup).append stores).append code).append count).append last

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)
    (h : Ready b s lo k) :
    (contract (GF := GF) cpu b s lo k).Valid phys (Tree.token cpu b rsw) cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply (path (rsw := rsw) cpu hc bank p cov ram h).consequence .rfl
  iintro H
  iexists done b s lo k
  iframe H
  ipureintro
  exact post p h

end M0.Runtime.FrameAllocator.Enlist
