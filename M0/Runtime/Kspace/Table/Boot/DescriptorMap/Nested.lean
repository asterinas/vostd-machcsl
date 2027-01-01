import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Range
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Final
import M0.Runtime.Kspace.Table.Cursor.New.Locked.Link

/-! The optimistic probe compares only nine index bits. The outer
interval bound supplies the missing high bits, so a single matching
slot covers the whole half-open interval, including an aligned end. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

theorem shiftedBase (lo : PAddr) :
    (Locked.base (Pack.Guard.atIndex 1) lo).toNat = lo.toNat / 2^30 * 2^30 := by
  change ((0xffffffffc0000000 : PAddr) &&& lo).toNat = _
  rw [BitVec.toNat_and,Nat.and_comm]
  have low := Nat.and_mod_two_pow (a := lo.toNat) (b := 0xffffffffc0000000) (n := 30)
  have high := Nat.and_div_two_pow (a := lo.toNat) (b := 0xffffffffc0000000) (n := 30)
  rw [show 0xffffffffc0000000 / 2^30 = 2^34 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by omega)] at high
  rw [show 0xffffffffc0000000 % 2^30 = 0 by decide,Nat.and_zero] at low
  change lo.toNat &&& 0xffffffffc0000000 = _
  omega

theorem withinSlot (p : Plan b) (small : Cursor.wide b.limit = false) (go : lower b = true) :
    (descriptorEnd b).toNat ≤ (descriptorStart b).toNat / 2^30 * 2^30 + 2^30 := by
  obtain ⟨first,ord,last⟩ := interval p small
  have pos : (1 : PAddr) ≤ descriptorEnd b := by rw [BitVec.le_def]; change 1 ≤ _; omega
  simp only [lower,Cursor.Child.descend,Bool.and_eq_true,decide_eq_true_eq] at go
  have hit := go.2
  rw [Cursor.Child.slot,Cursor.Child.slot,← BitVec.sub_eq_add_neg,BitVec.toNat_sub_of_le pos,
    show (1 : PAddr).toNat = 1 from rfl] at hit
  omega

theorem covers (p : Plan b) (small : Cursor.wide b.limit = false) (go : lower b = true) :
    Locked.Covers (Allocate.choice b) (descriptorStart b) (descriptorEnd b) := by
  unfold Allocate.choice
  split
  · exact .inl rfl
  refine .inr ⟨.second,rfl,?_⟩
  obtain ⟨_,ordered,_⟩ := interval p small
  have top := withinSlot p small go
  have anchor := shiftedBase (descriptorStart b)
  have lo : Locked.base (Pack.Guard.atIndex 1) (descriptorStart b) ≤ descriptorStart b :=
    by rw [BitVec.le_def]; omega
  have hi : Locked.base (Pack.Guard.atIndex 1) (descriptorStart b) ≤ descriptorEnd b :=
    by rw [BitVec.le_def]; omega
  constructor <;> simp only [Cursor.Dfs.Start.Slice.beginOffset,Cursor.Dfs.Start.Slice.endOffset,
    BitVec.toNat_sub_of_le lo,BitVec.toNat_sub_of_le hi]
  · omega
  change _ ≤ 512 * 2^21
  omega

theorem Allocate.Locked.ready (h : Allocate.Locked img b t z r a word)
    (p : Plan b) (small : Cursor.wide b.limit = false) (go : lower b = true) :
    Cursor.New.Locked.Ready b z (Allocate.guardPage b r a) cursorDepth DirectMap.Next.location
      (descriptorStart b) (descriptorEnd b) (Allocate.choice b) :=
  ⟨⟨cursorRoom,by decide +kernel⟩,by decide +kernel,h.stack,h.start,h.descriptor,h.locals,h.space,
    h.held,covers p small go⟩

end M0.Runtime.Kspace.Table.Boot.DescriptorMap
