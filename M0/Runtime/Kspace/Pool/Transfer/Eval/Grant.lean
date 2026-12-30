import M0.Runtime.Kspace.Pool.Transfer.Eval.Series

/-! A successful global allocation is passed to the local pool.
Orders below the local maximum need a proof that their buddy has
not also been transferred. Larger requests become a whole series. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected selected_spec counts)

variable {g m : Model} {x y : View} {a : PAddr} {k j : Nat}

structure Arrived (x y : View) (k : Nat) : Prop where
  clear : y.pending = none
  source : y.g.source.toNat ≤ (Serve.current x.g k).source.toNat + 2^k
  heads : y.g.heads = (Serve.current x.g k).heads
  lower : ∀ i, i < 17 → ∀ b ∈ y.l.heads i,
    b ∈ x.l.heads i ∨ (k = i ∧ b = Serve.block x.g k)

theorem grant (clear : x.pending = none) (hit : Serve.granted x.g k)
    (budget : x.g.source.toNat + (selected x.g k - k) ≤ 2^63-1)
    (room : (Serve.current x.g k).source.toNat + 2^k ≤ 2^63-1)
    (aligned : (Serve.block x.g k).toNat % Buddy.chunkBytes k = 0)
    (away : k < 17 → Buddy.buddyAddr (Serve.block x.g k) k ∉ x.l.heads k) :
    ∃ y, (∀ heap : Heap, Caller.Eval (model heap) x k y) ∧ Arrived x y k := by
  let a := Serve.block x.g k
  let u := after x k
  have take : alloc x k (some a) u := ⟨clear,by rw [ite_eq_left hit],fun _ => budget,rfl⟩
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have eq : u.pending = some ⟨a,min k 17,2^(k-17)⟩ := by
    simp only [u,after,hit,ite_true,a]
  by_cases small : k < 18
  · have once : u.pending = some ⟨a,k,1⟩ := by
      rw [eq,Nat.min_eq_left (by omega),Nat.sub_eq_zero_of_le (by omega),Nat.pow_zero]
    have send : insert u a k (credit u a k) := by
      refine ⟨⟨0,once⟩,fun ne => away (by omega),fun _ => ?_,rfl⟩
      change (Serve.current x.g k).source.toNat < 2^63-1
      omega
    refine ⟨_,fun _ => .small take small send,?_,?_,rfl,?_⟩
    · simp [credit,once]
    · exact Nat.le_trans (insert_source u.l a k) (Nat.add_le_add_left pos _)
    intro i _ b hb
    simp only [credit,Local.credit,Stock.insert] at hb
    split at hb
    · rename_i same
      subst i
      rcases List.mem_cons.mp hb with eq | old
      · exact .inr ⟨rfl,eq⟩
      exact .inl old
    exact .inl hb
  have large : 18 ≤ k := by omega
  have count : 2^(k-17) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  have many : u.pending = batch a (2^(k-17)) := by
    rw [eq,Nat.min_eq_right (by omega)]
    have npos : 0 < 2^(k-17) := Nat.pow_pos (by decide)
    cases h : 2^(k-17) with
    | zero => omega
    | succ n => rfl
  obtain ⟨y,steps,sent⟩ := series _ (x := u) rfl many
    (Nat.le_trans (Nat.add_le_add_left count _) room)
  refine ⟨_,fun h => .large take large aligned (steps h),sent.clear,
    Nat.le_trans sent.source (Nat.add_le_add_left count _),sent.heads,?_⟩
  intro i lo b hb
  rw [sent.lower i lo] at hb
  exact .inl hb

end M0.Runtime.Kspace.Pool.Transfer.Pools
