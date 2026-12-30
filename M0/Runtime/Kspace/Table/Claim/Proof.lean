import M0.Runtime.Kspace.Table.Claim.Registers
import M0.Runtime.Metadata.Fill.Write

/-! Link the conditional claim of the refcount to the two narrow
stores, vtable publication, release fence and final reference store. -/
namespace M0.Runtime.Kspace.Table.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped M0.Bare Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {s t u v : State} {a dst ra : PAddr} {b : BootConfig} {m n : Memory}

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (p : Plan b) (cov : Descriptor.covered b) (ram : b.ram.Within machine.ram)

include hc p cov ram

theorem fieldsPath (h : Ready b s a dst) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg wordPC
      ((State.mk (initialized b s a) (casMem b s a)).own cpu) fields modePC
      ((State.mk (initialized b s a) (tableMem b s a)).own cpu) := by
  have access := Tree.access cpu hc b rsw
  have low := Slot.field (rsw := rsw) cpu hc p cov ram h.frame (j := 0) (i := 0) (n := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have high := Slot.field (rsw := rsw) cpu hc p cov ram h.frame (j := 0) (i := 4) (n := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have ptr := Slot.dynamic (rsw := rsw) cpu hc p cov ram h.frame 6 (by decide)
  have add0 (a : PAddr) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rw [add0,add0] at low
  let r := initialized b s a
  have data : Has (casMem b s a) (Slot.pa b a 0) 4 :=
    Segment.narrow ((h.free.has 0).put _ _ _) (by decide)
  have flags : Has (dataMem b s a) (flag b a) 2 :=
    Segment.narrow (flagSpace p h.frame (((h.free.has 0).put _ _ _).put _ _ _)) (by decide)
  have methodSlot : Has (flagMem b s a) (Slot.pa b a 6) 8 :=
    (((h.free.has 6).put _ _ _).put _ _ _).put _ _ _
  have left := Fill.storeAt cpu hc access (s := ⟨r,casMem b s a⟩) .sw low
    wordPC word 11 12 0 (first s) rfl rfl data
  have right := Fill.storeAt cpu hc access (s := ⟨r,dataMem b s a⟩) .sh high
    halfPC half 11 15 4 (last s) (by
      change Unused.cursor a + 4 = Slot.va a 0 + 4
      rw [Slot.va,Nat.mul_zero,add0]; rfl) rfl flags
  have link := Fill.store cpu hc access (s := ⟨r,flagMem b s a⟩) ptr
    methodPC table 11 14 48 method rfl rfl methodSlot
  exact (left.append right).append link

include bank

theorem writePath (h : Ready b s a dst) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg prepPC
      ((taken b s a).own cpu) after exitPC
      ((State.mk (shared b s a) (written b s a)).own cpu) := by
  have access := Tree.access cpu hc b rsw
  have prepare := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (prepRun b s a)
  have fill := fieldsPath (rsw := rsw) cpu hc p cov ram h
  have release := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (shareRun (m := tableMem b s a) b a h.shared)
  have ref := Slot.dynamic (rsw := rsw) cpu hc p cov ram h.frame 5 (by decide)
  have slot : Has s.mem (Slot.pa b a 5) 8 := ⟨_,h.free.unused⟩
  have count := Fill.store cpu hc access (s := ⟨shared b s a,tableMem b s a⟩)
    ref refPC publish 11 12 40 1 rfl rfl ((((slot.put _ _ _).put _ _ _).put _ _ _).put _ _ _)
  exact ((prepare.append fill).append release).append count

def result (b : BootConfig) (s : State) (a dst : PAddr) : State :=
  ⟨shared b s a,Resolve.hitMemory dst a (written b s a)⟩

theorem path (h : Ready b s a dst) :
    Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg entry (s.own cpu)
      rows (jumpPc (s.regs.get 1)) ((result b s a dst).own cpu) := by
  have access := Tree.access cpu hc b rsw
  have start := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _
    (beforeRun h.pub h.arg h.frame)
  have cas := loop.machine (s := located b s a) cpu hc access
    (Slot.dynamic cpu hc p cov ram h.frame 5 (by decide)) rfl rfl h.free.unused
  have write := writePath (rsw := rsw) cpu hc bank p cov ram h
  have last := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ (leaveRun h p)
  exact ((start.append cas).append write).append last

end M0.Runtime.Kspace.Table.Claim
