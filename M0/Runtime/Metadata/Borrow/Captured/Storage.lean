import M0.Runtime.Metadata.DescriptorPath
import M0.Runtime.Geometry.PoolAP

/-! The two residual allocator ranges are still free after reserving
additional code windows and taking the descriptor array. Later page
table allocations use these live cursors and the same physical pool. -/
namespace M0.Runtime
open MachCSL M0.Early M0.Allocator M0.Regions.Normalize Geometry Pools

set_option maxRecDepth 32768
set_option maxHeartbeats 950000

theorem Pools.Cursors.Valid.keepAbove {s : Cursors} {r t : FreeRAM} {bank : RamBank}
    {bound : Nat} (valid : s.Valid r bank) (start : bound ≤ s.low.tail.toNat)
    (keep : ∀ p, bound ≤ p → r.free p → t.free p) : s.Valid t bank := by
  have move {c : Cursor} (v : c.Valid r bank) (lo : bound ≤ c.tail.toNat) :
      c.Valid t bank :=
    { v with free := fun p hi endAddr => keep p (Nat.le_trans lo hi) (v.free p hi endAddr) }
  refine ⟨move valid.low start,?_⟩
  rcases valid.high with empty | ⟨ordered,high⟩
  · exact .inl empty
  exact .inr ⟨ordered,move high (Nat.le_trans start (Nat.le_trans valid.low.ordered ordered))⟩

namespace Input

variable [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw)

theorem remainingAbove (geo : Suitable i.config) :
    Tail.apPA.toNat ≤ (Cursors.afterMetadata i.config).low.tail.toNat := by
  have plan := Allocation.fromInput i (i.validLayout geo) (geo.room i.supported.valid)
  have size : Cursors.Pages (FrameMeta.bytesFor i.config.ram) :=
    ⟨Nat.mul_pos (FrameMeta.countBounds plan.valid).1 (by decide),Nat.mul_mod_left ..⟩
  have progress := ((i.poolValid geo).step size).2.2.low
  rw [i.descriptorStep geo] at progress
  refine Nat.le_trans ?_ progress
  change Tail.apPA.toNat ≤ (BitVec.ofNat 64 (metaStart i.config)).toNat
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt plan.capacity.low (by decide)),
    Tail.apStart i.config]
  unfold metaStart copyStart copiesStart
  omega

theorem afterValidFor {p : Replay.Program} {img : Image}
    (geo : Suitable i.config) (code : ProgramCode img p) :
    (Cursors.afterMetadata i.config).Valid (i.afterDescriptorsFor p) machine.ram := by
  apply (i.afterValid geo).keepAbove (i.remainingAbove geo)
  intro addr lo prior
  refine ⟨⟨prior.1.1,?_⟩,prior.2⟩
  intro pc mem
  have before := of_decide_eq_true (List.all_eq_true.mp code.below pc mem)
  exact Or.inr (Nat.le_trans before (Nat.le_trans Tail.above lo))

end Input
end M0.Runtime
