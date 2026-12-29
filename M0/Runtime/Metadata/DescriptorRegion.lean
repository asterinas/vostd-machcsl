import M0.Runtime.Metadata.DescriptorReturn
import M0.Runtime.Geometry.PoolSequence
import M0.Runtime.Allocation.Frame

/-! Access to the selected descriptor array through the bootstrap
linear map. The allocation is rounded to pages, while the last store
only needs to reach the last tracked descriptor. -/

namespace M0.Runtime.Metadata.Descriptor
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Regions.Normalize
open Allocation Blocks FrameMeta

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

variable {b : BootConfig} {a : PAddr} {i j : Nat} {m t u : Memory} {r : RegMap}


def exitPC := rv_pc% KA.frameMeta [138]
def cell (a : PAddr) (i j : Nat) := a + BitVec.ofNat 64 (64 * i + 8 * j)
def ptr (a : PAddr) (i : Nat) := headPtr a + BitVec.ofNat 64 (64 * i)
def covered (b : BootConfig) :=
  (selectedCursor b).tail.toNat + 64 * frameCount b.ram ≤ linearLimit

instance (b : BootConfig) : Decidable (covered b) := by unfold covered; infer_instance

structure Region (b : BootConfig) (a : PAddr) : Prop where
  valid : b.Valid
  aligned : a.toNat % 4096 = 0
  inside : b.ram.contains a (bytesFor b.ram)

theorem used (b : BootConfig) : 64 * frameCount b.ram ≤ bytesFor b.ram := by
  rw [Nat.mul_comm]
  exact (pageCount_spec b.ram).1

theorem selected [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (x : Input machine dt pa fw) (h : Geometry.Suitable x.config) :
    Region x.config (selectedCursor x.config).tail := by
  have p := fromInput x (x.validLayout h) (h.room x.supported.valid)
  refine ⟨p.valid,(x.descriptorValid h).aligned,?_⟩
  by_cases low : lowRoom x.config
  · rw [selectedCursor,ite_eq_left low]
    have addr : (descriptorCursor x.config).tail.toNat = metaStart x.config :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt p.capacity.low (by decide))
    unfold RamBank.contains
    rw [addr]
    have bot := p.bottom
    rw [p.base] at bot
    have lo : (layoutFor x.config).kernelEnd ≤ metaStart x.config := by
      unfold metaStart copyStart copiesStart
      omega
    exact ⟨by omega,Nat.le_trans low.dtb (Nat.le_of_lt p.top.1)⟩
  rw [selectedCursor,ite_eq_right low]
  obtain ⟨first,above,last⟩ := x.fallback h low
  have top : (highCursor x.config).limit.toNat ≤ x.config.ram.limit := by
    rcases (Pools.range p.layout h.prefer).1 with empty | active
    · exact absurd empty.2.2 (Nat.not_le_of_gt above)
    exact active.2.2.2.1
  exact ⟨Nat.le_trans (Nat.le_of_lt h.before)
    (Nat.le_trans (show Geometry.imageStart ≤ 2^32 by decide +kernel) first),Nat.le_trans last top⟩

theorem lowCovered (h : lowRoom b) : covered b := by
  have le := used b
  have top : metaStart b + bytesFor b.ram ≤ 2^32 := Nat.le_trans h (Nat.min_le_right ..)
  unfold covered linearLimit
  rw [selectedCursor,ite_eq_left h]
  change (BitVec.ofNat 64 (metaStart b)).toNat + _ ≤ _
  rw [BitVec.toNat_ofNat]
  omega

namespace Region

variable (g : Region b a)
include g

theorem endFits : a.toNat + 64 * frameCount b.ram < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (used b) _) g.inside.2) g.valid.top

theorem offset (hi : i < frameCount b.ram) (hj : j < 8) :
    (cell a i j).toNat = a.toNat + 64 * i + 8 * j := by
  have top := g.endFits
  rw [cell,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),Nat.add_assoc]

theorem legal (hi : i < frameCount b.ram) (hj : j < 8)
    (top : a.toNat + 64 * (i+1) ≤ linearLimit) :
    physical (direct (cell a i j)) = cell a i j ∧ Early.legal (direct (cell a i j)) 8 b.ram = true := by
  have align := g.aligned
  obtain ⟨lo,up⟩ := g.inside
  have len := used b
  apply linear
  · rw [g.offset hi hj]; omega
  · rw [g.offset hi hj]; omega
  unfold RamBank.contains
  rw [g.offset hi hj]
  omega

theorem different (hi : i < frameCount b.ram) (hj : j < 8) {k l : Nat}
    (hk : k < frameCount b.ram) (hl : l < 8) (diff : i ≠ k ∨ j ≠ l) :
    apart (cell a i j) 8 (cell a k l) 8 := by
  unfold apart
  rw [g.offset hi hj,g.offset hk hl]
  omega

theorem stop (le : i ≤ frameCount b.ram) : ptr a i = stopPtr a b ↔ i = frameCount b.ram := by
  have eq : (frames b <<< 6) = BitVec.ofNat 64 (64 * frameCount b.ram) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,(sizes g.valid).2.1,BitVec.toNat_ofNat,Nat.mul_comm]
  rw [stopPtr,eq,BitVec.add_comm,ptr,BitVec.add_right_inj]
  have top := g.endFits
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at e
    omega
  rintro rfl
  rfl

end Region

theorem succPtr (a : PAddr) (i : Nat) : ptr a i + 64 = ptr a (i+1) := by
  rw [ptr,ptr,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem cellAddr (a : PAddr) (i j : Nat) (off : BitVec 12)
    (offset : (56 : PAddr) + off.signExtend 64 = BitVec.ofNat 64 (8 * j)) :
    ptr a i + off.signExtend 64 = direct (cell a i j) := by
  rw [ptr,headPtr,cell,direct_add,BitVec.ofNat_add,← offset]
  ac_rfl

end M0.Runtime.Metadata.Descriptor
