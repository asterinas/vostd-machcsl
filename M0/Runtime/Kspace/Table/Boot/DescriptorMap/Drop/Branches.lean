import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Leaves

/-! When the batch is complete, the only nonleaf on each release
path is the pointer installed by that descent. Preserve both interval
endpoints when the recursive call clamps them to the first GiB. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open DirectMap
open Cursor.Dfs.Start (Slice Depth)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {b : BootConfig} {s t u v z : State} {a word parent child : PAddr}
    {r : FreeRAM} {m : Memory} {i d : Nat} {l : Depth} {f : Bytes} {allow : PAddr → Prop}

abbrev pivot (b : BootConfig) := slot (.large .second) (descriptorStart b)

theorem packedEnd (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (lowerLeaf : width b = .base ∨ width b = .large .second) :
    (descriptorEnd b).toNat ≤ 0xffffe00000000000 + 2^30 := by
  have last := extent p small region done
  obtain ⟨first,hi,_⟩ := startBounds p small
  have bound := (progress p small region).2.1
  have align := (Page.fits_iff.mp (widthFits p small region)).2.2
  rcases lowerLeaf with tag|tag <;>
    simp only [firstIndex,slot,tag,Page.width,Depth.width,Depth.bits] at last bound align <;>
    omega

private theorem roundOuter (n : Nat) (pos : 0 < n) (le : n ≤ 2^30) :
    n / 2^30 + (if n % 2^30 = 0 then 0 else 1) = 1 := by
  by_cases h : n % 2^30 = 0
  · rw [ite_eq_left h]; omega
  rw [ite_eq_right h]; omega

theorem outerOnly (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (lowerLeaf : width b = .base ∨ width b = .large .second) :
    (scan b .third).first = 0 ∧ (scan b .third).stop = 1 := by
  obtain ⟨first,hi,_⟩ := startBounds p small
  have positive := (interval p small).2.1
  have bound := packedEnd p small region done lowerLeaf
  obtain ⟨lo,last⟩ := offsets p small .third
  rw [Slice.first,lo,Slice.stop,Slice.full,Slice.extra,last]
  change _ / 2^30 = 0 ∧ _ / 2^30 + (if _ % 2^30 = 0 then 0 else 1) = 1
  constructor
  · omega
  exact roundOuter ((descriptorEnd b).toNat - 0xffffe00000000000) (by omega) (by omega)

theorem innerOnly (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (tag : width b = .base) :
    (scan b .second).first = pivot b ∧ (scan b .second).stop = pivot b + 1 := by
  refine ⟨first p small (by intro e; cases e),?_⟩
  obtain ⟨first,hi,align⟩ := startBounds p small
  obtain ⟨pos,bound,_⟩ := progress p small region
  have last := extent p small region done
  rw [Slice.stop,Slice.full,Slice.extra,(offsets p small .second).2,last]
  simp only [firstIndex,slot,pivot,tag,scan,Page.width,Depth.width,Depth.bits] at bound ⊢
  split <;> omega

theorem bounded (b : BootConfig) (stop : (scan b .third).stop = 1) :
    (scan b .third).base.toNat + (scan b .third).stop * (scan b .third).depth.width < 2^64 := by
  rw [stop]
  exact (by decide +kernel : 0xffffe00000000000 + 1 * 2^30 < 2^64)

private theorem clamp (r : Slice) (lo : r.base.toNat ≤ r.low.toNat)
    (hi : r.high.toNat ≤ (Cursor.Dfs.Step.lower r 1).toNat) :
    Cursor.Dfs.Descend.child r 0 .second = {r with depth := .second} := by
  have start : Cursor.Dfs.Step.lower r 0 = r.base := by
    rw [Cursor.Dfs.Step.lower,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.zero_mul,BitVec.zero_add]
  have low : (if r.base.ult r.low then r.low else r.base) = r.low := by
    split
    · rfl
    next eq =>
      rw [BitVec.ult_iff_toNat_lt] at eq
      exact BitVec.eq_of_toNat_eq (by omega)
  have high : (if r.high.ult (Cursor.Dfs.Step.lower r 1) then
      r.high else Cursor.Dfs.Step.lower r 1) = r.high := by
    split
    · rfl
    next eq =>
      rw [BitVec.ult_iff_toNat_lt] at eq
      exact BitVec.eq_of_toNat_eq (by omega)
  rw [Cursor.Dfs.Descend.child,start,low,show 0+1 = 1 by rfl,high]

theorem innerRange (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (lowerLeaf : width b = .base ∨ width b = .large .second) :
    Cursor.Dfs.Descend.child (scan b .third) 0 .second = scan b .second := by
  have stop := (outerOnly p small region done lowerLeaf).2
  apply clamp (scan b .third) (startBounds p small).1
  rw [Cursor.Dfs.Descend.lowerNat (r := scan b .third) (j := 1)
    (by omega) (by omega) (bounded b stop),Nat.one_mul,Nat.add_comm]
  exact packedEnd p small region done lowerLeaf

theorem pointer (inv : Cached.Inventory) (i : Nat) :
    Table.Enter.selected (Attach.page inv i) i = Borrow.Encode.encoded (Attach.fresh inv) 0 := by
  rw [Attach.page,AllocEntry.Install.updated,
    ← PTE.Write.updated,PTE.Write.selected,ite_eq_left rfl]

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
