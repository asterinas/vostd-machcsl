import M0.Runtime.Geometry.PoolAP
import M0.Runtime.Geometry.PoolCalls

/-! Allocation calls for an arbitrary hart count followed by one
contiguous descriptor allocation. This models the allocator invocations
in order. It does not execute the AP caller's copy or publication loop. -/

namespace M0.Runtime.Pools.AP
open MachCSL M0.Early M0.Regions.Normalize M0.Processors Cursors Allocation

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def withDescriptors (b : BootConfig) := requests b.harts ++ [FrameMeta.bytesFor b.ram]

/-- After the table and page-sized copies, the descriptor array
must fit in one piece, even if both tails together are large enough. -/
def capacity (s : Cursors) (b : BootConfig) : Prop :=
  let t := (s.run (requests b.harts)).2
  let n := FrameMeta.bytesFor b.ram
  Enough s b.harts ∧ (t.low.tail.toNat + n ≤ t.low.limit.toNat ∨
    t.high.tail.toNat + n ≤ t.high.limit.toNat)

variable {s : Cursors} {b : BootConfig} {pool : FreeRAM} {bank : RamBank}

theorem capacity_iff (v : s.Valid pool bank) :
    Success (s.run (withDescriptors b)).1 ↔ capacity s b := by
  have tail (t : Cursors) (n : Nat) : (t.step n).1 ≠ none ↔
      t.low.tail.toNat + n ≤ t.low.limit.toNat ∨ t.high.tail.toNat + n ≤ t.high.limit.toNat := by
    rw [ne_eq,failed]
    omega
  have both (xs ys : List Event) : Success (xs ++ ys) ↔ Success xs ∧ Success ys := by
    simp [Success,or_imp,forall_and]
  rw [withDescriptors,Cursors.run_append]
  simp only [both,success_iff v,capacity,Cursors.run]
  simp [Success,tail]

theorem bounded (v : b.Valid) (count : b.harts < 2^32) :
    ∀ n ∈ withDescriptors b, Batch.Bounded n := by
  intro n mem
  rcases List.mem_append.mp mem with ap | array
  · refine ⟨AP.pages _ _ ap,?_⟩
    unfold requests at ap
    split at ap
    · rcases List.mem_cons.mp ap with rfl | rest
      · unfold M0.Processors.Request.bytesFor
        omega
      rw [(List.mem_replicate.mp rest).2]
      decide
    contradiction
  rw [List.mem_singleton.mp array]
  refine ⟨⟨Nat.mul_pos (FrameMeta.countBounds v).1 (by decide),Nat.mul_mod_left ..⟩,?_⟩
  have ht := v.top
  unfold FrameMeta.bytesFor FrameMeta.pageCount FrameMeta.frameCount
  omega

/-- Both success and resource exhaustion refine the same checked
RISC-V function. The table or any later request may use either pool. -/
theorem allocateBoot {pre : State} {f : CallFrame} (valid : b.Valid) (count : b.harts < 2^32)
    (image : imageBank.Within b.ram) (v : s.Valid pool bank) (h : Batch.Ready b pre s f) :
    Batch.Result b pre s (withDescriptors b) pool bank f ∧
    (Success (s.run (withDescriptors b)).1 ↔ capacity s b) ∧
    (s.run (withDescriptors b)).1.Pairwise (fun a d => ∀ p, a.covers p → ¬ d.covers p) := by
  have result := Batch.verify image _ (bounded valid count) v h
  exact ⟨result,capacity_iff v,result.chain.disjoint⟩

theorem linkedBoot [platform : Board] {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (h : Geometry.Suitable i.config) :
    (start i.config).run (withDescriptors i.config) =
      (events i.config (i.config.harts-1) ++
        [⟨some (selectedCursor i.config).tail,FrameMeta.bytesFor i.config.ram⟩],
        Cursors.afterMetadata i.config) := by
  have p := fromInput i (i.validLayout h) (h.room i.supported.valid)
  rw [withDescriptors,Cursors.run_append,linked p]
  simp only [Cursors.run,i.descriptorStep h]

end M0.Runtime.Pools.AP
