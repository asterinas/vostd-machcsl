import M0.Runtime.Kspace.Table.AllocEntry.Read
import M0.Runtime.Kspace.Table.AllocEntry.Dispatch

/-! Link the stack and vtable steps through a translated read of the
parent's level. Allocator execution begins at the linked method, with
all nine spills preserved in the caller's frame. -/
namespace M0.Runtime.Kspace.Table.AllocEntry
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1700000

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} {b : BootConfig} {img : Image}
    {s : State} {root value : PAddr} {d idx : Nat} {l : BitVec 8}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc bank p cov ram

theorem prefixPath (h : Ready b s root d idx value l) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      prefixRows checkPC (((loaded s d root).set 21 (l.setWidth 64)).own cpu) := by
  have start := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _ (pushRun h)
  have read := loadLevel (rsw := rsw) (s := loaded s d root) cpu hc p cov ram h.frame
    levelPC level 10 21 rfl ((h.room.writes s).keep h.level (h.room.away p h.frame))
  exact start.append read

theorem run (h : Ready b s root d idx value l) (a : Allocate img s value l) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg
      entry (s.own cpu) startRows Next.allocator (t.own cpu) ∧ Called s t d l := by
  have head := prefixPath (rsw := rsw) cpu hc bank p cov ram h
  have invoke := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (allocateRun h a)
  exact ⟨_,head.append invoke,post img h⟩

end M0.Runtime.Kspace.Table.AllocEntry
