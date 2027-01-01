import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ReleaseSlots
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropLink
import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Nested

/-! Discharge the recursive DFS contract from the actual installed
pages. The middle scan has an optional level-one child. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v z w y j : State} {a word : PAddr}
    {img : Image} {r : FreeRAM} {x : BitVec 32} {real : BootImage} {i k : Nat}

theorem outerSlot (word : PAddr) (r : FreeRAM) (a : PAddr) (rest : b.limit.toNat % 2^30 ≠ 0) :
    Table.Enter.selected (finalTable b r a word) (count b) = Encode.encoded (newPage b r a) 0 := by
  rw [finalTable,ite_eq_right rest,extendedSlot,ite_eq_left rfl]
  rfl

theorem outerLeaves (word : PAddr) (r : FreeRAM) (a : PAddr) (small : Cursor.wide b.limit = false)
    (rest : b.limit.toNat % 2^30 ≠ 0) : Release.Scan.Leaves (finalTable b r a word) (count b) := by
  intro i hi
  rw [finalTable,ite_eq_right rest,extendedSlot,ite_eq_right (Nat.ne_of_lt hi),← Linear.slot]
  exact Linear.leaves word small i hi

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem releaseMiddle (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (drop : DroppedTail b t u r a word)
    (call : Release.Branch.Call b u v (a+4096) (newPage b r a) cursorDepth (Cursor.Dfs.slice b.limit) (count b)) :
    ∃ w, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Release.entryPC
      iprop(v.own cpu ∗ block (newPage b r a) 4096 (middlePage b r a word))
      Release.Branch.program (jumpPc (v.regs.get 1))
      iprop(w.own cpu ∗ block (newPage b r a) 4096 (middlePage b r a word)) ∧
      Release.Branch.Returned b v w (newPage b r a) (cursorDepth-112) (released b r a) := by
  have last := lastEntry (Cursor.Range.ofPlan p cov) small rest
  have h : Release.Enter.Ready b v (newPage b r a) (cursorDepth-112) (subrange b) :=
    call.enter p drop.ready (by decide +kernel) last (midDepth small)
      (Cursor.Dfs.sliceBound p cov) drop.middle drop.midLevel
  have flag := call.flag p drop.ready.room drop.middle drop.midFlag
  have stop := (subrangeSlots p cov small rest).2
  have leaves := midLeaves word r a small
  by_cases exactEnd : b.limit.toNat % 2^21 = 0
  · rw [ite_eq_left exactEnd,Nat.add_zero] at stop
    have ready : Release.Ready b v (newPage b r a) (cursorDepth-112) (subrange b)
        (middlePage b r a word) :=
      ⟨h,drop.midRegion,flag,fun i _ hi => leaves i (by rwa [←stop])⟩
    obtain ⟨w,path,out⟩ := Release.run (rsw := rsw) cpu hc image p cov ram ready
    exact ⟨w,Replay.Program.embedTransition path (fun _ hit => List.mem_append_left _ hit),
      Release.Branch.ofLeaves h.frame h.room out (.inr (.inl rfl))⟩
  rw [ite_eq_right exactEnd] at stop
  have frame := drop.last exactEnd
  exact Release.Branch.withBase cpu hc image p cov ram (.inr (.inl rfl)) (.inr (.inr ⟨exactEnd,rfl⟩))
    h drop.midRegion flag stop (midSlot word r a small exactEnd)
    (fitsFrame frame small) (fun i _ => leaves i) frame
    (call.level p drop.ready.room frame (drop.lastLevel exactEnd))
    (call.flag p drop.ready.room frame (drop.lastFlag exactEnd)) (by decide +kernel)

theorem releaseOuter (small : Cursor.wide b.limit = false) (rest : b.limit.toNat % 2^30 ≠ 0)
    (drop : DroppedTail b t u r a word) :
    ∃ v, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Release.entryPC
      iprop((u.own cpu ∗ block (a+4096) 4096 (finalTable b r a word)) ∗
        block (newPage b r a) 4096 (middlePage b r a word))
      Release.Branch.program (jumpPc (u.regs.get 1))
      iprop((v.own cpu ∗ block (a+4096) 4096 (finalTable b r a word)) ∗
        block (newPage b r a) 4096 (middlePage b r a word)) ∧
      Release.Branch.Returned b u v (a+4096) cursorDepth (released b r a) :=
  Release.Branch.descend cpu hc image p cov ram _ (.inl rfl) drop.ready drop.region drop.flag
    (lastEntry (Cursor.Range.ofPlan p cov) small rest) (outerSlot word r a rest)
    (fitsFrame drop.middle small) (fun i _ => outerLeaves word r a small rest i)
    (fun _ => releaseMiddle cpu hc image p cov ram small rest drop)


end M0.Runtime.Kspace.Table.Boot.Linear.Fill
