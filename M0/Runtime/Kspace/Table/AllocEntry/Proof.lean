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

variable {argPtr refPtr : PAddr}

theorem prefixPath (h : Indirect b s root d argPtr refPtr value l) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      prefixRows checkPC (((loaded s d root argPtr refPtr).set 21 (l.setWidth 64)).own cpu) := by
  have start := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _ (pushRun h)
  have read := loadLevel (rsw := rsw) (s := loaded s d root argPtr refPtr) cpu hc p cov ram h.frame
    levelPC level 10 21 rfl ((h.room.writes s).keep h.level (h.room.away p h.frame))
  exact start.append read

def decisionRows := prefixRows ++ code (check ++ present)

/-- Stop just before dispatch. Neither the vtable contents nor a
successful allocation are needed to determine this branch. -/
theorem decision (h : Indirect b s root d argPtr refPtr value l)
    (inner : l ≠ 1) (empty : value &&& 1 = 0) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      decisionRows allocatePC ((tested s d root l value argPtr refPtr).own cpu) := by
  have head := prefixPath (rsw := rsw) cpu hc bank p cov ram h
  have choose := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (testRun h inner empty)
  exact head.append choose

theorem run (h : Ready b s root d idx value l) (a : Allocate img s value l) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg
      entry (s.own cpu) startRows Next.allocator (t.own cpu) ∧ Called s t d l := by
  have head := decision (rsw := rsw) cpu hc bank p cov ram h.indirect a.inner a.empty
  have invoke := Early.run_pathWith bank cpu cfg hc (Tree.access cpu hc b rsw) _ _ _ _ _
    (dispatchRun (s := tested s d root l value)
      (Next.keepReadOnly (h.room.writes s) a.ro h.room.below) a.data)
  refine ⟨_,?_,post img h⟩
  simpa only [called,startRows,decisionRows,code,List.map_append,List.append_assoc] using
    head.append invoke

end M0.Runtime.Kspace.Table.AllocEntry
