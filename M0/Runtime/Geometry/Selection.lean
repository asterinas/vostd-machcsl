import M0.Runtime.Geometry.SelectionScan
import M0.Runtime.Geometry.Selection.Release

/-! Publish the two selected ranges and both cursors. A nonempty
high range triggers a second level test before the release store. -/

namespace M0.Runtime.Geometry
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early
open M0.Regions.Normalize M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

namespace Selection

abbrev descriptor (l : RegionLayout) := descriptorFor (answer l)
abbrev inspect (l : RegionLayout) := inspectFor (answer l)

/-- A proof for the live, locked descriptor with arbitrary old bytes.
The schedule depends only on the normalized physical layout. -/
def SelectOK (l : RegionLayout) : Prop :=
  ∀ (r : RegMap) (xs d vs : Bytes),
    let table := Allocator.seedFor l.regions vs
    Early.observe Allocator.checkPC
      ⟨setupRegs r,lockedMem (write xs 0x98 8 Allocator.retPC) d table⟩
      (sites (route l)) Allocator.retPC (inspect l) = some (Allocator.tableMem table)

theorem selectOK {l : RegionLayout} (v : l.Valid) (prefer : Prefer l) : SelectOK l := by
  intro r xs d vs
  have ok : ∀ x ∈ l.regions, SoundRow x := by
    intro x hx
    obtain ⟨n,_,_,top⟩ := (FrameMeta.Extrema.ofPartition v.partition v.top).entries x hx
    exact ⟨by unfold Region.stop; omega,top⟩
  have run := selectTable ok (by intro h; cases h) (by change 6 ≤ 512; decide) r xs d vs
  obtain ⟨path,out⟩ := specialize v prefer
  have br : (answer l).hasHigh = (route l).hasHigh := by
    have h : (!(answer l).hasHigh) = !(route l).hasHigh := highBranch v prefer
    simpa only [Bool.not_not] using congrArg Bool.not h
  dsimp only at run
  rw [← path,out,br] at run
  exact run

end Selection

end M0.Runtime.Geometry

namespace M0.Allocator
open M0.Rust.PostFdt Iris Iris.BI Iris.ProofMode
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early Regions.Normalize M0.Runtime.Geometry
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

private theorem write_lock : write (Publish.bytes 0) 0 4 1 = Publish.bytes 1 := by
  funext i
  unfold write Publish.bytes
  split
  · rw [Nat.sub_zero]
  · rename_i h
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [nthByte,BitVec.getLsbD_extractLsb']
    rw [BitVec.getLsbD_of_ge (0 : BitVec 32) (8 * i+j) (by omega),
        BitVec.getLsbD_of_ge (1 : BitVec 32) (8 * i+j) (by omega)]

private theorem sameRegs (r : RegMap) : Selection.setupRegs (acquired r) = acquired r := by
  unfold Selection.setupRegs
  rw [set_known _ _ _ (show (acquired r).get 2 = sp by kernel_rfl),
    set_known _ _ _ (show (acquired r).get 8 = KA.allocator by kernel_rfl),
    set_known _ _ _ (show (acquired r).get 10 = 1 by kernel_rfl),
    set_known _ _ _ (show (acquired r).get 11 = 0 by kernel_rfl)]

private theorem sameInspect : Selection.inspect linkedRegions = inspect linkedRegions := by
  funext s
  have desc : Selection.descriptorFor (Selection.answer linkedRegions) = fun ys => selected ys linkedRegions := by
    funext ys
    kernel_rfl
  obtain ⟨r,m⟩ := s
  match m with
  | a :: b :: d :: rest =>
    simp only [Selection.inspect, Selection.inspectFor, inspect, desc]
  | [] | [_] | [_,_] => rfl

theorem certificate : SelectOK linkedRegions := by
  intro r xs vs
  have v := Selection.selectOK linked_valid (by unfold Prefer; decide +kernel) (acquired r)
    (stored r xs) (fun _ => 0) vs
  have ret := (checkWord_eq _ _).mp (presence r xs)
  dsimp only at v
  rw [sameRegs,Regions.Dram.unchanged _ ret,Selection.lockedMem,write_lock,sameInspect,
    show Selection.sites (Selection.route linkedRegions) = program by kernel_rfl] at v
  exact v

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem allocate (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (hs : r.get 2 = KernelInit.linked.second)
    (xs vs : Bytes) (h : describes vs) :
    path (GF := GF) cpu c callPC
      iprop(((gprFile cpu r ∗ block (phys sp) 0xa0 xs) ∗ status lockPA 0) ∗
        block (lockPA+8) 56 (fun _ => 0) ∗ owns (tableMem vs))
      extraRows retPC (result (r.get 3) cpu vs) :=
  certificate.allocate cpu hc r hs xs vs h

end M0.Allocator
