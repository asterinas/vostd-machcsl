import M0.Runtime.Kspace.Pool.Success.Spec
import M0.Runtime.Kspace.Pool.Split.Boot
import M0.Runtime.Kspace.Pool.GlobalSearch.Proof

/-! An initialized list member contributes its entire byte count to
the published total. Thus a successful search supplies the budget
for the requested order, even when it needs a split. -/
namespace M0.Runtime.Kspace.Pool.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Pools
open M0.Regions.Normalize
open GlobalSearch (selected)
open Drain (finalModel)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

variable {b : BootConfig} {c : Cursors} {pool : FreeRAM}
    {s u : State} {r : RegMap} {a : PAddr} {req k : Nat} {xs : List PAddr}

theorem publishedAmount {lock} (pub : Drain.Published b c s.mem lock) :
    (finalModel b c).amount.toNat = Drain.availableBytes b c := by
  have eq : (finalModel b c).amount = BitVec.ofNat 64 (Drain.availableBytes b c) :=
    congrArg Prod.fst (Option.some.inj (pub.stored.amount.symm.trans pub.count))
  rw [eq,pub.exactSize]

theorem budget {lock} (pub : Drain.Published b c s.mem lock)
    (hit : a ∈ (finalModel b c).heads k) (le : req ≤ k) :
    Buddy.chunkBytes req ≤ (finalModel b c).amount.toNat := by
  have mem := Drain.member.mp hit
  obtain ⟨before,after,eq⟩ := List.append_of_mem mem
  rw [publishedAmount pub,← pub.sum,eq,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  have lower : Buddy.chunkBytes req ≤ Buddy.chunkBytes k :=
    (Nat.eq_or_lt_of_le le).elim (fun e => e ▸ Nat.le_refl _) (fun lt => Nat.le_of_lt (Split.grow lt))
  exact Nat.le_trans lower (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem ready (p : Plan b) (supply : Captured.Supply b c pool) (cov : Descriptor.covered b)
    (choice : Choose.Ready b (finalModel b c) req s r) (stack : r.get 2 = Pool.stack)
    (framed : Framed s.mem) (pub : Drain.Published b c s.mem 1)
    (track : Track.Published (Track.region b) s.mem) (dispatch : Finish.Dispatch s.mem)
    (small : selected (finalModel b c) req < 32)
    (head : (finalModel b c).heads (selected (finalModel b c) req) = a :: xs)
    (step : Remove.Post b s u req (selected (finalModel b c) req) a xs
      ((finalModel b c).tag (selected (finalModel b c) req))) :
    Ready b (finalModel b c) req (selected (finalModel b c) req) a s r u := by
  have member : a ∈ (finalModel b c).heads (selected (finalModel b c) req) := by
    rw [head]; exact List.mem_cons_self
  exact ⟨choice,stack,framed,track,dispatch,rfl,small,
    Split.Interior.ofPublished p supply cov pub small member,
    budget pub member (GlobalSearch.selected_spec _ choice.small).lower,_,head,step⟩

end M0.Runtime.Kspace.Pool.Success
