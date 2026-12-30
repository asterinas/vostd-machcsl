import M0.Runtime.Kspace.Pool.LocalInsert.Code

/-! Cover either ID branch, both forms of list splice and every
successful or unsuccessful lookup by one duplicate-free PC set. -/
namespace M0.Runtime.Kspace.Pool.LocalInsert
open MachCSL M0.Early FrameAllocator FrameAllocator.Insertion
open FrameAllocator.Lists (Model)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

theorem Rear.subset (keep : Bool) (xs : List PAddr) : Rear.route keep xs ⊆ Rear.rows := by
  intro row hit
  cases keep <;> cases xs <;>
    simp only [Rear.route,Rear.rows,Rear.spliceRows,Rear.emptyRows,Rear.moreRows,
      List.isEmpty_cons,List.isEmpty_nil,Bool.false_eq_true,ite_true,ite_false,Early.code,
      List.map_append,List.mem_append,List.not_mem_nil] at hit ⊢ <;> grind only

theorem lookupSubset (b : BootConfig) (a : PAddr) : code (Resolve.trace b a) ⊆ Resolve.rows := by
  intro row hit
  unfold Resolve.trace Resolve.sites at hit
  cases left : Resolve.below b a <;> cases right : Resolve.above b a <;>
    simp only [Resolve.rows,left,right,Bool.false_eq_true,ite_true,ite_false,Early.code,List.map_append,
      List.mem_append] at hit ⊢ <;> grind only

theorem approachSubset (b : BootConfig) (lo : PAddr) (k : Nat) :
    code (Check.approach b lo k) ⊆ Check.rows ++ Resolve.rows := by
  intro row hit
  have sub := @lookupSubset b (Buddy.buddyAddr lo k) row
  unfold Check.approach selectSites at hit
  split at hit
  · simp only [Check.rows,Early.code,List.map_append,List.mem_append] at hit ⊢
    grind only
  split at hit <;>
    simp only [Check.rows,maximal,Inspect.approach,Early.code,List.map_append,List.mem_append]
      at hit sub ⊢ <;> grind only

theorem Check.subset (b : BootConfig) (lo : PAddr) (k : Nat) (old : PAddr) :
    Check.route b lo k old ⊆ Check.rows ++ Resolve.rows := by
  intro row hit
  have sub := @approachSubset b lo k row
  simp only [Check.route,Check.trace] at hit
  split at hit
  · split at hit <;>
      simp only [Check.rows,List.mem_append] at hit sub ⊢ <;> grind only
  exact sub hit

theorem subset (b : BootConfig) (lo : PAddr) (k : Nat) (l : Model) :
    route b lo k l ⊆ rows := by
  intro row hit
  have check := @Check.subset b lo k (l.tag k) row
  have rear := @Rear.subset (reuse b lo k l) (l.heads k) row
  simp only [route,rows,localRows,Entry.rows,Entry.after,Resolve.sites,Resolve.rows,
    Bool.false_eq_true,ite_false,Early.code,List.map_append,List.mem_append] at hit check rear ⊢
  grind only

end M0.Runtime.Kspace.Pool.LocalInsert
