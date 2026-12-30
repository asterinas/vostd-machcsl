import M0.Runtime.Kspace.Pool.Success.Boot
import M0.Runtime.Kspace.Pool.Success.Coverage
import M0.Runtime.FrameAllocator.Insertion.Stack

/-! Interior pages of a free block are unlinked slots. Retain this
fact for every remaining block, including each half put back by a
split. The next allocation can then use its own selected block. -/
namespace M0.Runtime.Kspace.Pool.Success
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Pools
open M0.Regions.Normalize
open FrameAllocator.Lists (Model Block)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {m n : Model} {before after : Memory} {s u t : State} {r : RegMap}
    {a x y : PAddr} {i j req k : Nat}

theorem Inventory.initial {c : Cursors} {pool : FreeRAM} {lock}
    (p : Plan b) (supply : Captured.Supply b c pool) (cov : Descriptor.covered b)
    (pub : Drain.Published b c before lock) : Inventory b before (Drain.finalModel b c) :=
  fun _ small _ hit => Split.Interior.ofPublished p supply cov pub small hit

theorem Exclusive.unlisted (unique : Exclusive m) (hit : x ∈ m.heads i)
    (lo : x.toNat < y.toNat) (hi : y.toNat < x.toNat + Buddy.chunkBytes i) :
    Unlisted m y := by
  intro j _ member
  have same := unique (x := ⟨x,i⟩) (y := ⟨y,j⟩) (pos := y.toNat) hit member
    ⟨Nat.le_of_lt lo,hi⟩ ⟨Nat.le_refl _,Block.lt ⟨y,j⟩⟩
  exact Nat.ne_of_lt lo (congrArg BitVec.toNat (congrArg Block.addr same))

theorem rightInterior (old : Split.Interior b before a k) (small : k < 32)
    (lt : i < k) : Split.Interior b before (Split.right a i) i := by
  refine ⟨old.half small lt,?_⟩
  intro y frame lo hi
  have edge := old.right_nat small lt
  have high : Buddy.chunkBytes (i+1) ≤ Buddy.chunkBytes k :=
    (Nat.eq_or_lt_of_le lt).elim (fun eq => eq ▸ Nat.le_refl _)
      (fun less => Nat.le_of_lt (Split.grow less))
  rw [Split.double] at high
  exact old.free frame (by omega) (by omega)

theorem Inventory.distribute (old : Inventory b before n)
    (source : Split.Interior b before a k) (small : k < 32) :
    Inventory b before (Split.distribute a req k n) := by
  induction k generalizing n with
  | zero => exact old
  | succ i ih =>
    rw [Split.distribute]
    split
    · apply ih _ ⟨source.smaller (Nat.le_succ _),fun f lo hi =>
        source.free f lo (Nat.lt_trans hi (Nat.add_lt_add_left (Split.grow (Nat.lt_succ_self _)) _))⟩
        (by omega)
      intro j hj x hit
      by_cases eq : i = j
      · subst j
        simp only [Stock.insert,ite_true,List.mem_cons] at hit
        rcases hit with rfl | prior
        · exact rightInterior source small (Nat.lt_succ_self _)
        exact old i hj x prior
      exact old j hj x (by simpa only [Stock.insert,eq,ite_false] using hit)
    exact old

theorem Inventory.updateBy (old : Inventory b before m)
    (source : Split.Interior b before a k) (small : k < 32)
    (unique : Exclusive (result m req k a))
    (keep : ∀ {y}, Slot.Frame b y → Slot.Cell b before y → Covered (result m req k a) y.toNat →
      Unlisted (result m req k a) y → Lists.Copy b before after y) :
    Inventory b after (result m req k a) := by
  have pop : Inventory b before (Stock.pop m k) := by
    intro j hj x hit
    apply old j hj
    by_cases eq : k = j
    · subst j; simp only [Stock.pop,ite_true] at hit; exact List.mem_of_mem_tail hit
    simpa only [Stock.pop,eq,ite_false] using hit
  have prior : Inventory b before (result m req k a) := pop.distribute source small
  intro j hj x hit
  have inv := prior j hj x hit
  refine ⟨inv.toBlock,?_⟩
  intro y frame lo hi
  have cell := inv.free frame lo hi
  exact Lists.Copy.cell (keep frame cell ⟨⟨x,j⟩,hit,Nat.le_of_lt lo,hi⟩
    (unique.unlisted hit lo hi)) cell

theorem Inventory.update (old : Inventory b before m) (stock : Stock.Buckets b before m)
    (source : Split.Interior b before a k) (small : k < 32)
    (copy : Preserves b m (result m req k a) before after)
    (unique : Exclusive (result m req k a)) : Inventory b after (result m req k a) :=
  old.updateBy source small unique fun frame cell _ out =>
    copy frame (stock.free cell) (.inr out)

theorem Post.inventory (post : Post b m req k a s r t) (ready : Ready b m req k a s r u)
    (unique : Exclusive m) (old : Inventory b s.mem m) :
    Inventory b t.mem (result m req k a) :=
  old.update (Stock.Stored.ofLists ready.choice.stored).toBuckets ready.interior ready.small
    post.copy (ready.coverage unique).unique

theorem Post.released (post : Post b m req k a s r t) (ready : Ready b m req k a s r u) :
    Insertion.Released b t.mem a := by
  obtain ⟨_,head,_⟩ := ready.detached
  have hit : a ∈ m.heads k := head.symm ▸ List.mem_cons_self
  obtain ⟨_,_,node⟩ := (ready.choice.stored.bucket _ ready.small).chain.get hit
  exact Insertion.Released.ofHead node post.shape post.unused post.unlinked

end M0.Runtime.Kspace.Pool.Success
