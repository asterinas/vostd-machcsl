import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Start
import M0.Runtime.Kspace.Table.Cursor.Dfs.Open

/-! All descriptor bytes fall under the same level-three node.
The first and last level-three entries can nevertheless be different. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.Dfs.Start

def slice (b : BootConfig) : Slice :=
  ⟨.third,0xffffe00000000000,descriptorStart b,descriptorEnd b⟩

theorem interval (p : Plan b) (small : Cursor.wide b.limit = false) :
    0xffffe00000000000 ≤ (descriptorStart b).toNat ∧
      (descriptorStart b).toNat < (descriptorEnd b).toNat ∧
      (descriptorEnd b).toNat ≤ 0xffffe08000000000 := by
  obtain ⟨start,pos,width,last,_⟩ := descriptorRange p small
  have bound := (FrameMeta.endpoints p.valid).2
  have base := (FrameMeta.countBounds p.valid).2.1
  have size := (Descriptor.sizes p.valid).2.2.2.1
  simp only [Cursor.wide,decide_eq_false_iff_not] at small
  rw [descriptorEnd,last,start]
  omega

theorem valid (p : Plan b) (small : Cursor.wide b.limit = false) : (slice b).Valid := by
  obtain ⟨base,ord,stop⟩ := interval p small
  have left : (0xffffe00000000000 : PAddr) ≤ descriptorStart b := base
  have right : (0xffffe00000000000 : PAddr) ≤ descriptorEnd b := Nat.le_trans base (Nat.le_of_lt ord)
  constructor <;> simp only [Slice.beginOffset,Slice.endOffset,slice,BitVec.toNat_sub_of_le left,
    BitVec.toNat_sub_of_le right]
  · change (descriptorStart b).toNat - 0xffffe00000000000 < (descriptorEnd b).toNat - 0xffffe00000000000
    omega
  change (descriptorEnd b).toNat - 0xffffe00000000000 ≤ 512 * 2^30
  omega

theorem mask (v : PAddr)
    (left : 0xffffe00000000000 ≤ v.toNat) (right : v.toNat < 0xffffe08000000000) :
    (0xffffff8000000000 : PAddr) &&& v = 0xffffe00000000000 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change 0xffffff8000000000 &&& v.toNat = 0xffffe00000000000
  have low := Nat.and_mod_two_pow (a := 0xffffff8000000000) (b := v.toNat) (n := 39)
  have high := Nat.and_div_two_pow (a := 0xffffff8000000000) (b := v.toNat) (n := 39)
  rw [show v.toNat / 2^39 = 0x1ffffc0 by omega] at high
  change _ = 0x1ffffc0 at high
  rw [show 0xffffff8000000000 % 2^39 = 0 by decide,Nat.zero_and] at low
  omega

theorem aligned (p : Plan b) (small : Cursor.wide b.limit = false) :
    Cursor.Lock.alignedMask b.limit &&& (slice b).low = (slice b).base := by
  have bits : Cursor.Lock.alignedMask b.limit = 0xffffff8000000000 := by
    unfold Cursor.Lock.alignedMask Cursor.Lock.alignedMaskAt Cursor.Lock.amountAt
      Cursor.Lock.timesNineAt Cursor.Lock.countAt
    rw [Cursor.level,small]
    rfl
  obtain ⟨base,ord,stop⟩ := interval p small
  rw [bits]
  exact mask _ base (Nat.lt_of_lt_of_le ord stop)

theorem level (small : Cursor.wide b.limit = false) :
    (slice b).depth.level = Cursor.Lock.byteLevel b.limit := by
  rw [Cursor.Lock.byteLevel,Cursor.level,small]
  rfl

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
