import M0.Runtime.Kspace.Pool.Transfer.Pools.Stack

/-! A global hit removes exactly one interval, not the entire larger
block selected by the search. The rest stays available for the next
recursive invocation. A miss preserves all descriptors. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected)
open Serve (current granted block)
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1900000

variable {b : BootConfig} {g m : Model} {s t : State} {before : Memory} {x : View}
    {d k : Nat} {a : PAddr}

theorem absent (outside : ¬Success.Covered m a.toNat) : Success.Unlisted m a :=
  fun i _ hit => outside ⟨⟨a,i⟩,hit,Nat.le_refl _,Lists.Block.lt ⟨a,i⟩⟩

theorem hitCoverage (h : Global.Ready b m d k s) (hit : granted m k)
    (unique : Success.Exclusive m) :
    Success.Coverage m (current m k) (block m k) k := by
  obtain ⟨xs,head⟩ := Global.head h.small hit
  rw [Serve.current,ite_eq_left hit]
  exact Success.Coverage.take unique head (h.lists.bucket _ hit).nodup (h.interior hit).toBlock
    hit (GlobalSearch.selected_spec m h.small).lower

theorem inventory (h : Global.Ready b m d k s) (post : Global.Post b m d k s t)
    (old : Success.Inventory b s.mem m) (unique : Success.Exclusive m) :
    Success.Inventory b t.mem (current m k) ∧ Success.Exclusive (current m k) ∧
      ∀ pos, Success.Covered (current m k) pos → Success.Covered m pos := by
  have copy : Success.Preserves b m (current m k) s.mem t.mem := post.copy
  by_cases hit : granted m k
  · have cov := hitCoverage h hit unique
    refine ⟨?_,cov.unique,fun pos mem => ((cov.remaining pos).mp mem).1⟩
    have after := cov.unique
    rw [Serve.current,ite_eq_left hit] at copy after ⊢
    exact old.update h.lists (h.interior hit) hit copy after
  rw [Serve.current,ite_eq_right hit] at copy ⊢
  refine ⟨?_,unique,fun _ mem => mem⟩
  intro j hj a mem
  have held := old j hj a mem
  refine ⟨held.toBlock,?_⟩
  intro y f lo hi
  have cell := held.free f lo hi
  have out := h.lists.free cell
  exact Lists.Copy.cell (copy f out (.inr out)) cell

theorem queue (post : Global.Post b m d k s t)
    (hit : granted m k) :
    Queue b t.mem ⟨block m k,min k 17,2^(k-17)⟩ := by
  have interior := post.interior hit
  have endAt : (Pending.mk (block m k) (min k 17) (2^(k-17))).stop =
      (block m k).toNat + Buddy.chunkBytes k := by simp only [Pending.stop,pieces]
  refine ⟨Nat.pow_pos (by decide),?_,interior.frame,(interior.smaller (Nat.min_le_left _ _)).aligned,
    endAt.symm ▸ interior.stop,post.released hit,?_⟩
  · change 1 < 2^(k-17) → min k 17 = 17
    intro many
    apply Nat.min_eq_right
    apply Nat.le_of_not_gt
    intro lt
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt),Nat.pow_zero] at many
    omega
  intro a frame lo hi
  rw [endAt] at hi
  exact interior.free frame lo hi

theorem Live.allocate (old : Live b g before x s.mem) (h : Global.Ready b x.g d k s)
    (post : Global.Post b x.g d k s t) (clear : x.pending = none) : Live b g before (after x k) t.mem := by
  obtain ⟨inv,uniq,sub⟩ := Pools.inventory h post old.inventory old.unique
  refine ⟨post.pair h Local.table (by decide +kernel) old.stored,post.pub old.pub,
    post.dispatch old.dispatch,inv,?_,uniq,?_,
    old.partition.allocate clear (fun found => hitCoverage h found old.unique),?_,?_⟩
  · change Success.Inventory b t.mem x.l
    refine old.localInventory.copy ?_
    intro a f hit
    have off : ¬Success.Covered x.g a.toNat := fun glob => old.partition.disjoint _ glob hit
    intro j v w hj
    exact post.copy f (absent off) (.inr (absent (fun yes => off (sub _ yes)))) w hj
  · intro p eq
    simp only [after] at eq
    split at eq
    · rename_i hit
      exact Option.some.inj eq ▸ queue post hit
    cases eq
  · intro q n v word ok
    exact post.keep (old.keep word ok) ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1⟩
  intro a frame outside j v word hj
  have off : ¬Success.Covered x.g a.toNat := fun hit => outside (old.globalFrom _ hit)
  exact post.copy frame (absent off) (.inr (absent (fun hit => off (sub _ hit))))
    (old.copy frame outside word hj) hj

end M0.Runtime.Kspace.Pool.Transfer.Pools
