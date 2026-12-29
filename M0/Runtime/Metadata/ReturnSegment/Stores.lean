import M0.Runtime.Metadata.ReturnSegment.Spec
import M0.Runtime.Metadata.Borrow.Segment.Subword
import M0.Runtime.Metadata.Steps

/-! The return slot contains the two bounds and a one-byte success
tag. Narrowing the stack access requires no fact about its old bytes. -/
namespace M0.Runtime.Metadata.ReturnSegment
open MachCSL LeanRV64D M0.Early Allocation Borrow
open FrameMeta (metaSP)
open PadIntegral (Read)
open Scan (Interval)

set_option maxRecDepth 65536
set_option maxHeartbeats 950000

def storeOps (k : SegmentKind) : List Instruction :=
  [⟨storesPCAt k,storesPCAt k+4,.store .sd 10 19 8⟩,
   ⟨storesPCAt k+4,storesPCAt k+8,.store .sd 10 6 16⟩,
   ⟨storesPCAt k+8,storesPCAt k+12,.store .sb 10 0 0⟩,
   ⟨storesPCAt k+12,storesPCAt k+14,.jump 0 (-0x124)⟩]

theorem storesDecoded (k : SegmentKind) : (saveAt k).map Site.instruction = storeOps k := by
  cases k <;> kernel_rfl

def memory (dest : PAddr) (m : Memory) (x : Interval) : Memory :=
  put (physical dest) 1 0
    (put (physical (dest+16)) 8 x.hi (put (physical (dest+8)) 8 x.lo m))

structure Stored (dest : PAddr) (m : Memory) (x : Interval) : Prop where
  ok : Read imageBank (memory dest m x) dest 1 0
  lo : Read imageBank (memory dest m x) (dest+8) 8 x.lo
  hi : Read imageBank (memory dest m x) (dest+16) 8 x.hi
  writes : Writes m (memory dest m x) (physical dest) 24

variable {m : Memory} {q : RegMap} {x : Interval}

theorem storeRun (k : SegmentKind) {dest : PAddr} (allowed : dest = metaSP+224 ∨ dest = metaSP+88)
    (space : Walk.StackSpace m) (result : q.get 10 = dest)
    (lo : q.get 19 = x.lo) (hi : q.get 6 = x.hi) :
    Early.run (storesPCAt k) ⟨q,m⟩ (saveAt k) imageBank =
      some (popPCAt k,⟨q,memory dest m x⟩) ∧ Stored dest m x := by
  have slots : Has m (physical (dest+8)) 8 ∧ Has m (physical (dest+16)) 8 ∧ Has m (physical dest) 1 := by
    refine ⟨space ?_,space ?_,Segment.narrow (space ?_) (by decide)⟩
    all_goals rcases allowed with rfl | rfl <;> decide +kernel
  obtain ⟨alo,ahi,flag⟩ := slots
  have bhi := ahi.put (physical (dest+8)) 8 x.lo
  have ready := (flag.put (physical (dest+8)) 8 x.lo).put (physical (dest+16)) 8 x.hi
  have accesses : legal (dest+8) 8 imageBank = true ∧ legal (dest+16) 8 imageBank = true ∧
      legal dest 1 imageBank = true := by
    rcases allowed with rfl | rfl <;> decide +kernel
  obtain ⟨v1,v2,v3⟩ := accesses
  constructor
  · apply Instruction.link (storesDecoded k)
    unfold storeOps
    erw [Segment.store (op := .sd) v1 alo x.lo (by rw [result]; rfl) (by exact lo),
      Segment.store (op := .sd) v2 bhi x.hi (by rw [result]; rfl) (by exact hi),
      Segment.store (op := .sb) v3 ready 0 (by rw [result]; exact BitVec.add_zero _),Steps.jump (popPCAt k)
        (by cases k <;> kernel_rfl) (by cases k <;> decide +kernel)]
    rfl
  refine ⟨⟨v3,same ready 0⟩,⟨v1,?_⟩,⟨v2,?_⟩,?_⟩
  · refine other (other (same alo _) ?_ _) ?_ _
    all_goals rcases allowed with rfl | rfl <;> decide +kernel
  · refine other (same bhi _) ?_ _
    rcases allowed with rfl | rfl <;> decide +kernel
  refine (((Writes.store m (physical (dest+8)) 8 x.lo).widen ?_ ?_).trans
    ((Writes.store _ (physical (dest+16)) 8 x.hi).widen ?_ ?_)).trans
    ((Writes.store _ (physical dest) 1 0).widen ?_ ?_)
  all_goals rcases allowed with rfl | rfl <;> decide +kernel

end M0.Runtime.Metadata.ReturnSegment
