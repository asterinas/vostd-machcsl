import M0.Runtime.Geometry.Compact.Spec

/-! Interpret the compacted lengths as physical intervals. The machine
checks only the discriminant. Contiguity and a representable upper bound
are what make its modular size additions exact. -/
namespace M0.Runtime.Geometry.Normalize.Compact
open MachCSL LeanRV64D M0.Bare M0.Mapped M0.Early M0.Regions
open M0.Regions.Normalize M0.Regions.Normalize.Merge M0.Runtime.Geometry.Conditions

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def taggedAt (rs : List Region) (a : Nat) (t : BitVec 8) :=
  ∃ x ∈ rs, x.contains a ∧ x.tag = t

private theorem tagged_cons {rs : List Region} {x : Region} {a : Nat} {t : BitVec 8} :
    taggedAt (x :: rs) a t ↔ (x.contains a ∧ x.tag = t) ∨ taggedAt rs a t := by
  simp [taggedAt]

private theorem squash_partition {lo hi : Nat} {x : Region} {rs : List Region}
    (hp : Partition lo hi (x :: rs)) (top : hi < 2^64) :
    Partition lo hi (squash x rs) ∧
    ∀ a t, taggedAt (squash x rs) a t ↔ taggedAt (x :: rs) a t := by
  induction rs generalizing x lo with
  | nil => exact ⟨hp,fun _ _ => Iff.rfl⟩
  | cons y ys ih =>
    obtain ⟨start,positive,page,aligned,tail⟩ := hp
    rw [squash]
    split
    · rename_i same
      have endY := Nat.lt_of_le_of_lt (tail.bounds.2 y List.mem_cons_self).2 top
      obtain ⟨adj,_,_,alignY,later⟩ := tail
      have stop := union_stop adj.symm endY
      have pair : Partition lo hi (unionRow x y :: ys) := by
        rw [Partition,union_size adj.symm endY,stop]
        exact ⟨start,by omega,page,by omega,later⟩
      obtain ⟨part,tags⟩ := ih pair
      refine ⟨part,fun a t => ?_⟩
      rw [tags,tagged_cons,tagged_cons (x := x),tagged_cons (x := y)]
      have span : (unionRow x y).contains a ↔ x.contains a ∨ y.contains a := by
        rw [Region.contains,stop]
        change x.start.toNat ≤ a ∧ _ ↔ _
        unfold Region.contains Region.stop
        unfold Region.stop at adj
        omega
      rw [span,same]
      change ((_ ∨ _) ∧ x.tag = t) ∨ _ ↔ _
      rw [or_and_right,or_assoc]
    · obtain ⟨part,tags⟩ := ih tail
      refine ⟨⟨start,positive,page,aligned,part⟩,fun a t => ?_⟩
      rw [tagged_cons,tagged_cons (rs := y :: ys),tags]

theorem preserves {lo hi : Nat} {rs : List Region} (hp : Partition lo hi rs)
    (top : hi < 2^64) : Partition lo hi (compact rs) ∧
    ∀ a t, taggedAt (compact rs) a t ↔ taggedAt rs a t := by
  cases rs
  · exact ⟨hp,fun _ _ => Iff.rfl⟩
  exact squash_partition hp top

def separated (rs : List Region) := rs.IsChain fun x y => x.tag ≠ y.tag

private theorem squash_shape (x : Region) (rs : List Region) :
    ∃ y ys, squash x rs = y :: ys ∧ y.tag = x.tag ∧ separated (y :: ys) ∧ ys.length ≤ rs.length := by
  induction rs generalizing x with
  | nil => exact ⟨x,[],rfl,rfl,by simp [separated],by simp⟩
  | cons y ys ih =>
    rw [squash]
    split
    · obtain ⟨z,zs,h,tag,sep,len⟩ := ih (unionRow x y)
      exact ⟨z,zs,h,tag,sep,Nat.le_succ_of_le len⟩
    · rename_i ne
      obtain ⟨z,zs,h,tag,sep,len⟩ := ih y
      rw [h]
      exact ⟨x,z :: zs,rfl,rfl,List.isChain_cons_cons.mpr ⟨tag ▸ Ne.symm ne,sep⟩,
        Nat.succ_le_succ len⟩

theorem shape (rs : List Region) :
    separated (compact rs) ∧ (compact rs).length ≤ rs.length ∧ (compact rs = [] ↔ rs = []) := by
  cases rs with
  | nil => simp [compact,separated]
  | cons x xs =>
    obtain ⟨y,ys,eq,_,sep,len⟩ := squash_shape x xs
    rw [compact,eq]
    exact ⟨sep,Nat.succ_le_succ len,by simp⟩

theorem fixedPoint {rs : List Region} (h : separated rs) : compact rs = rs := by
  match rs with
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys =>
    obtain ⟨ne,tail⟩ := List.isChain_cons_cons.mp h
    rw [compact,squash,ite_eq_right (Ne.symm ne)]
    exact congrArg (x :: ·) (fixedPoint tail)

theorem idempotent (rs : List Region) : compact (compact rs) = compact rs :=
  fixedPoint (shape rs).1

end M0.Runtime.Geometry.Normalize.Compact
