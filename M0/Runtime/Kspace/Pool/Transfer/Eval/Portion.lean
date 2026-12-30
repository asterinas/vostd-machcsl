import M0.Runtime.Kspace.Pool.Transfer.Eval.Grant

/-! After a failed search all higher orders are empty. Calls made
by that failure can only pop the very order they request. Thus all
blocks transferred below order 17 were already on the original lists.
No assumption is needed about the relative locations of order-17
blocks created by the large-block loop. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected selected_spec counts)

variable {g m : Model} {x y : View} {a : PAddr} {k j : Nat}

def Separated (g : Model) : Prop :=
  ∀ ⦃i a⦄, i < 17 → a ∈ g.heads i → Buddy.buddyAddr a i ∉ g.heads i

structure Initial (g : Model) : Prop where
  aligned : ∀ ⦃i a⦄, i < 32 → a ∈ g.heads i → a.toNat % Buddy.chunkBytes i = 0
  separated : Separated g
  budget : g.source.toNat + 31 + 2^31 ≤ 2^63-1

structure Portion (g : Model) (x : View) : Prop where
  clear : x.pending = none
  remaining : ∀ i, x.g.heads i ⊆ g.heads i
  sent : ∀ i, i < 17 → x.l.heads i ⊆ g.heads i

def Ceiling (x : View) (k : Nat) : Prop :=
  ∀ i, k < i → i < 32 → counts x.g i = 0

theorem miss_zero (small : k < 32) (miss : ¬ Serve.granted x.g k) :
    ∀ i, k ≤ i → i < 32 → counts x.g i = 0 := by
  unfold Serve.granted at miss
  intro i lo hi
  exact (selected_spec x.g small).skipped i lo (by omega)

theorem Ceiling.exact_order (roof : Ceiling x k) (small : k < 32)
    (hit : Serve.granted x.g k) : selected x.g k = k := by
  have h := selected_spec x.g small
  exact Nat.le_antisymm
    (Nat.le_of_not_gt fun hi => h.nonzero hit (roof _ hi hit)) h.lower

structure Descended (g : Model) (x y : View) (k : Nat) : Prop where
  portion : Portion g y
  higher : ∀ i, k < i → y.g.heads i = x.g.heads i
  source : y.g.source.toNat ≤ x.g.source.toNat + 2^k

theorem Descended.ceiling (h : Descended g x y k) (roof : Ceiling x k) :
    Ceiling y k := by
  intro i lo hi
  rw [counts,h.higher i lo]
  exact roof i lo hi

theorem Portion.grant (ok : Initial g) (p : Portion g x)
    (small : k < 32) (same : selected x.g k = k) (hit : Serve.granted x.g k)
    (room : x.g.source.toNat + 2^k ≤ 2^63-1) :
    ∃ y, (∀ heap : Heap, Caller.Eval (model heap) x k y) ∧ Descended g x y k := by
  have old : Serve.block x.g k ∈ g.heads k := by
    have head := Global.member small hit
    rw [same] at head
    exact p.remaining k head
  have cur : Serve.current x.g k = Stock.debit (Stock.pop x.g k) k := by
    rw [Serve.current,ite_eq_left hit,Success.result,same,Split.distribute_done]
  have budget : x.g.source.toNat + (selected x.g k - k) ≤ 2^63-1 := by
    have nz : 0 < 2^k := Nat.pow_pos (by decide)
    omega
  obtain ⟨y,steps,done⟩ := Pools.grant p.clear hit budget (by rw [cur]; exact room)
    (ok.aligned small old) (fun lo mem => ok.separated lo old (p.sent k lo mem))
  have eq := done.heads
  rw [cur] at eq
  refine ⟨y,steps,⟨done.clear,?_,?_⟩,?_,?_⟩
  · intro i a ha
    apply p.remaining i
    rw [eq] at ha
    simp only [Stock.debit,Stock.pop] at ha
    split at ha
    · rename_i e
      subst i
      exact List.mem_of_mem_tail ha
    exact ha
  · intro i lo a ha
    rcases done.lower i lo a ha with prior | ⟨rfl,rfl⟩
    · exact p.sent i lo prior
    exact old
  · intro i lo
    simp only [eq,Stock.debit,Stock.pop,show k ≠ i by omega,ite_false]
  have bound := done.source
  rw [cur] at bound
  exact bound

end M0.Runtime.Kspace.Pool.Transfer.Pools
