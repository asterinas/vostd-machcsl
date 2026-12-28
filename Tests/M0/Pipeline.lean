import M0.Runtime.Geometry.Pipeline.Link

/-! Unsorted, overlapping input records cross 4 GiB. A reservation
splits the two tied low ranges, while adjacent high records coalesce.
Check allocation from a dirty, serialized publication, including failure
and retry in the high pool. -/

namespace Tests.M0.Pipeline
open MachCSL _root_.M0 _root_.M0.Bare _root_.M0.Early _root_.M0.Regions.Normalize
open _root_.M0.Runtime _root_.M0.Runtime.Allocation _root_.M0.FrameMeta
open _root_.M0.Runtime.Geometry.Normalize _root_.M0.Runtime.Geometry.Selection
open _root_.M0.Runtime.Geometry.Pipeline

set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

private def raw := [span 0xffffd000 0x100002000 8,span 0xffffc000 0xffffe000 8,
  span 0xffffd000 0xfffff000 2,span 0x100002000 0x100004000 8]
private def limit := 0x100004000
private def bank : RamBank := ⟨0x1000,0x100010000⟩
private def dirty : Bytes := fun _ => 0xa5
private def table := Search.result raw limit
private def bytes : Bytes := fun i => source table dirty (i - 0x38)

private theorem input : _root_.M0.Runtime.Geometry.Pipeline.Input raw limit := by
  refine ⟨by decide,?_,by decide,?_,?_,by decide +kernel⟩
  · simp only [raw,List.forall_mem_cons]; decide +kernel
  · decide +kernel
  simp only [raw,Search.cuts,List.forall_mem_cons]
  decide +kernel

private theorem backing : Backing raw limit bank := by
  constructor
  · simp only [raw,List.forall_mem_cons]; decide +kernel
  refine ⟨0xffffc000,by decide,by decide,⟨_,List.mem_cons_of_mem _ List.mem_cons_self,
    rfl,by unfold Region.contains; decide +kernel⟩,?_⟩
  simp only [raw,List.forall_mem_cons,Region.contains]
  decide +kernel

private theorem pub : Publication raw limit [Metadata.table bytes] bytes := by
  have sep : View.separated [Metadata.table bytes] := by simp [View.separated]
  have has : View.hasSpan [Metadata.table bytes] (Metadata.table bytes) := by
    refine ⟨_,List.mem_cons_self,⟨Nat.le_refl _,Nat.le_refl _⟩,?_⟩
    intro i _; rw [Nat.sub_self,Nat.zero_add]
  refine ⟨sep,has,(Metadata.publishedTable_iff sep has input.capacity).mpr ?_⟩
  have eq : slice bytes 0x38 = source table dirty := by
    funext i
    simp only [slice,bytes,Nat.add_sub_cancel_left]
  rw [eq]
  exact sourceEncoding input.capacity dirty

private def ns := [0x1000,0x3000,0x2000,0x1000]
private def expected : List Pools.Cursors.Event :=
  [⟨some 0xffffc000,0x1000⟩,⟨some 0x100000000,0x3000⟩,⟨none,0x2000⟩,⟨some 0x100003000,0x1000⟩]

example :
    let pools := vacant.select table
    ∃ t out k, Early.run Allocator.checkPC (entryState (fun _ => 0) dirty dirty bytes)
      ((pre ++ trace vacant table) ++ (finish true).flatten) bank = some (Allocator.retPC,t) ∧
      Batch.Calls (input.backed backing).arena (caller t KA.frameMeta) pools.cursors
        expected out (pools.cursors.run ns).2 k := by
  have bounded : ∀ n ∈ ns, Batch.Bounded n := by
    simp only [ns,List.forall_mem_cons,Batch.Bounded,Pools.Cursors.Pages]; decide
  obtain ⟨t,run,_,result⟩ := input.initialize pub backing (by constructor <;> decide +kernel) (by decide)
    (fun _ => 0) dirty dirty KA.frameMeta ns bounded
  obtain ⟨out,k,calls,_⟩ := result.returned
  have eq : events raw limit ns = expected := by kernel_rfl
  rw [← eq]
  exact ⟨t,out,k,run,calls⟩

end Tests.M0.Pipeline
