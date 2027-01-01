import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop.Span
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Move

/-! A completed equal-size batch determines the exact reverse scan.
Every word in that interval is an installed leaf with its original PPN,
regardless of the A/D policy selected at boot. -/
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

theorem extent (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) :
    (descriptorEnd b).toNat =
      (descriptorStart b).toNat + mappedLeaves b * (width b).width := by
  have size := (progress p small region).2.2.1
  rw [done,show (0 : PAddr).toNat = 0 by rfl,Nat.zero_add] at size
  have bound := (initialRange p small region).1.virtual
  change (descriptorStart b + length b).toNat = (descriptorStart b).toNat + mappedBytes b
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt bound,size]

private theorem exactRange (narrow : l ≠ .fourth) (x n : Nat)
    (lo : 0xffffe00000000000 ≤ x) (align : x % l.width = 0) :
    let size := x + n * l.width - 0xffffe00000000000
    size / l.width + (if size % l.width = 0 then 0 else 1) =
      (x - 0xffffe00000000000) / l.width + n := by
  have pos : 0 < l.width := by cases l <;> decide +kernel
  have rem : (x - 0xffffe00000000000) % l.width = 0 := by
    cases l with
    | fourth => exact (narrow rfl).elim
    | second | third => simp only [Depth.width,Depth.bits] at align ⊢; omega
  dsimp only
  rw [show x + n * l.width - 0xffffe00000000000 =
    (x - 0xffffe00000000000) + n * l.width by omega]
  have rest : ((x - 0xffffe00000000000) + n * l.width) % l.width = 0 := by
    rw [Nat.add_mul_mod_self_right,rem]
  rw [ite_eq_left rest,Nat.add_zero,Nat.add_mul_div_right _ _ pos]

theorem leafRange (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (tag : width b = .large l) :
    (scan b l).first = firstIndex b ∧
    (scan b l).stop = firstIndex b + mappedLeaves b := by
  obtain ⟨size,_,align⟩ := Page.fits_iff.mp (widthFits p small region)
  have cap : (length b).toNat ≤ 2^33 := (descriptorRange p small).2.2.1
  have narrow : l ≠ .fourth := by
    rintro rfl
    rw [tag] at size
    change 2^39 ≤ _ at size
    omega
  have start : (scan b l).first = firstIndex b := by
    rw [first p small narrow,firstIndex,tag]
  refine ⟨start,?_⟩
  have last := extent p small region done
  have lo := (startBounds p small).1
  rw [tag] at last align
  rw [← start,Slice.first,Slice.stop,Slice.full,Slice.extra,(offsets p small l).1,
    (offsets p small l).2,last]
  change (descriptorStart b).toNat % l.width = 0 at align
  exact exactRange narrow (descriptorStart b).toNat (mappedLeaves b) lo align

theorem leafAddress (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (more : i < mappedLeaves b) :
    Borrow.Encode.Fits (Install.Series.pos (width b) (base b) i) := by
  exact (initialSpan p small region).encodes (initialBound p small region) more

theorem leaf (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (word : PAddr) (lo : firstIndex b ≤ i) (hi : i < firstIndex b + mappedLeaves b) :
    Release.Scan.Leaf (Table.Enter.selected (data b word) i) := by
  rw [contents,ite_eq_left ⟨lo,hi⟩]
  exact Linear.flagsLeaf word (Linear.decodePage
    (leafAddress (i := i-firstIndex b) p small region (by omega)) (Borrow.Leaf.byte word)).2

theorem leafReady (p : Plan b) (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (tag : width b = .large l)
    (enter : Release.Enter.Ready b t child d (scan b l))
    (mapped : Memset.Region b.ram child 4096) (safe : Has t.mem (Unlock.flag b child) 1) :
    Release.Ready b t child d (scan b l) (data b word) := by
  refine ⟨enter,mapped,safe,?_⟩
  obtain ⟨start,stop⟩ := leafRange p small region done tag
  rw [start,stop]
  exact fun _ => leaf p small region word

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem releaseLeaves (small : Cursor.wide b.limit = false) (region : Backed b)
    (done : bytesLeft b = 0) (tag : width b = .large l)
    (enter : Release.Enter.Ready b t child d (scan b l))
    (mapped : Memset.Region b.ram child 4096) (safe : Has t.mem (Unlock.flag b child) 1)
    (ok : allow child) (word : PAddr) :
    ∃ u, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg KA.unlockCursor
      iprop(t.own cpu ∗ block child 4096 (data b word)) Release.Branch.program
      (jumpPc (t.regs.get 1)) iprop(u.own cpu ∗ block child 4096 (data b word)) ∧
      Release.Branch.Returned b t u child d allow := by
  obtain ⟨u,path,out⟩ := Release.run (rsw := rsw) cpu hc image p cov ram
    (leafReady (word := word) p small region done tag enter mapped safe)
  exact ⟨u,Replay.Program.embedTransition path (fun _ hit => List.mem_append_left _ hit),
    Release.Branch.ofLeaves enter.frame enter.room out ok⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Drop
