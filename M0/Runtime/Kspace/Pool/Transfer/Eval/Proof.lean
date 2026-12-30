import M0.Runtime.Kspace.Pool.Transfer.Eval.Portion

/-! Existence of a complete recursive transfer starting with an empty
local pool. The root allocation may split an arbitrary larger block.
After a miss, the recursion stays under the decreasing order ceiling. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open GlobalSearch (selected selected_spec counts)

variable {g m : Model} {x y : View} {a : PAddr} {k j : Nat}

theorem descend (ok : Initial g) (p : Portion g x)
    (small : k < 32) (roof : Ceiling x k)
    (room : x.g.source.toNat + 2^k ≤ 2^63-1) :
    ∃ y, (∀ heap : Heap, Caller.Eval (model heap) x k y) ∧ Descended g x y k := by
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    by_cases hit : Serve.granted x.g k
    · exact p.grant ok small (roof.exact_order small hit) hit room
    let u := after x k
    have eq : u.g = x.g := by simp [u,after,Serve.current,hit]
    have miss : alloc x k none u :=
      ⟨p.clear,by rw [ite_eq_right hit],fun found => False.elim (hit found),rfl⟩
    have part : Portion g u := by
      refine ⟨by simp [u,after,hit],?_,p.sent⟩
      rw [eq]
      exact p.remaining
    by_cases stop : k < 2
    · refine ⟨_,fun _ => .empty miss stop,part,fun i _ => by rw [eq],?_⟩
      rw [eq]
      exact Nat.le_add_right _ _
    have inner : Ceiling u (k-1) := by
      intro i lo hi
      rw [eq]
      exact miss_zero small hit i (by omega) hi
    have cost : 2^k = 2^(k-1) + 2^(k-1) := by
      rw [← Nat.mul_two,← Nat.pow_succ,show (k-1).succ = k by omega]
    have first : u.g.source.toNat + 2^(k-1) ≤ 2^63-1 := by
      rw [eq]
      rw [cost] at room
      have pos : 0 < 2^(k-1) := Nat.pow_pos (by decide)
      omega
    obtain ⟨y,left,mid⟩ := ih (k-1) (by omega) part (by omega) inner first
    obtain ⟨z,right,done⟩ := ih (k-1) (by omega) mid.portion (by omega) (mid.ceiling inner)
      (by have bound := mid.source; rw [eq] at bound; rw [cost] at room; omega)
    refine ⟨_,fun h => .pair miss (by omega) (left h) (right h),done.portion,?_,?_⟩
    · intro i hi
      rw [done.higher i (by omega),mid.higher i (by omega),eq]
    have bound := mid.source
    have bound' := done.source
    rw [eq] at bound
    rw [cost]
    omega

theorem eval (ok : Initial g) (small : k < 32) :
    ∃ y, (∀ heap : Heap, Caller.Eval (model heap) (initial g) k y) ∧ y.pending = none := by
  have bound := ok.budget
  have cost : 2^k ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hit : Serve.granted g k
  · have top : selected g k < 32 := hit
    have budget : g.source.toNat + (selected g k - k) ≤ 2^63-1 := by omega
    have room : (Serve.current g k).source.toNat + 2^k ≤ 2^63-1 := by
      have := current_source g k budget; omega
    have multiple : Buddy.chunkBytes k ∣ Buddy.chunkBytes (selected g k) :=
      Nat.mul_dvd_mul_right (Nat.pow_dvd_pow _ (selected_spec g small).lower) _
    have aligned := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans multiple
      (Nat.dvd_of_mod_eq_zero (ok.aligned top (Global.member small hit))))
    obtain ⟨y,steps,done⟩ := grant (x := initial g) rfl hit budget room aligned
      (fun _ mem => by cases mem)
    exact ⟨y,steps,done.clear⟩
  have p : Portion g (initial g) :=
    ⟨rfl,fun _ _ h => h,fun _ _ _ h => by cases h⟩
  have roof : Ceiling (initial g) k :=
    fun i lo hi => miss_zero (x := initial g) small hit i (Nat.le_of_lt lo) hi
  obtain ⟨y,steps,done⟩ := descend ok p small roof
    (by change g.source.toNat + 2^k ≤ _; omega)
  exact ⟨y,steps,done.portion.clear⟩

end M0.Runtime.Kspace.Pool.Transfer.Pools
