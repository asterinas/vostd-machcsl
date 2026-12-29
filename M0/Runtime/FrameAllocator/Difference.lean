import M0.Runtime.Metadata.Scan.Model
import M0.Runtime.Metadata.Mark.Select.Spec

/-! The iterator subtracts one reserved interval at a time. With an
empty exclusion it returns the whole input followed by an empty
piece, using an all-ones upper bound on the left. -/
namespace M0.Runtime.FrameAllocator
open MachCSL Metadata M0.Regions.Normalize Pools
open Scan (Interval)

structure Pair where
  left : Interval
  right : Interval

namespace Pair

def select (p : Pair) : Option Scan.Side :=
  if p.left.nonempty then some .left
  else if p.right.nonempty then some .right
  else none

def get (p : Pair) : Scan.Side → Interval
  | .left => p.left
  | .right => p.right

theorem found {p : Pair} {k : Scan.Side} (ok : p.select = some k) :
    (p.get k).nonempty = true := by
  unfold select at ok
  split at ok
  · cases Option.some.inj ok
    exact ‹p.left.nonempty = true›
  split at ok
  · cases Option.some.inj ok
    exact ‹p.right.nonempty = true›
  contradiction

end Pair

def source (x : Region) : Interval := ⟨x.start,Mark.Select.stop x⟩
def lower (a : Arena) (low : PAddr) : Interval := ⟨a.lowBase,low⟩
def upper (a : Arena) (high : PAddr) : Interval := ⟨a.highBase,high⟩

def boundary (d : Interval) : PAddr := if d.nonempty then d.lo else -1

def cut (x d : Interval) : Pair :=
  if d.nonempty then ⟨x.before d,x.after d⟩ else ⟨x,d⟩

theorem leftLo (x d : Interval) : (cut x d).left.lo = x.lo := by
  unfold cut
  split <;> rfl

theorem leftHi (x d : Interval) :
    (cut x d).left.hi = if x.hi.ult (boundary d) then x.hi else boundary d := by
  unfold cut boundary
  split
  · rfl
  simp only [BitVec.ult_eq_decide,decide_eq_true_eq]
  split
  · rfl
  apply BitVec.eq_of_toNat_eq
  change x.hi.toNat = 18446744073709551615
  have bound := x.hi.isLt
  have upper : ¬ x.hi.toNat < 18446744073709551615 := by assumption
  omega

theorem rightPiece (x d : Interval) :
    (cut x d).right =
      if d.nonempty then ⟨if d.hi.ult x.lo then x.lo else d.hi,x.hi⟩ else d := by
  unfold cut
  split <;> rfl

theorem difference (x d : Interval) (v : PAddr) :
    ((cut x d).left.contains v ∨ (cut x d).right.contains v) ↔
      x.contains v ∧ ¬d.contains v := by
  unfold cut
  split
  · exact x.difference d v
  rename_i empty
  have miss : ¬ d.contains v := by
    exact fun hit => empty (decide_eq_true (Nat.lt_of_le_of_lt hit.1 hit.2))
  simp [miss]

theorem separated (x d : Interval) (p q : PAddr) (before : (cut x d).left.contains p)
    (after : (cut x d).right.contains q) : p < q := by
  unfold cut at before after
  split at before
  · rename_i active
    rw [ite_eq_left active] at after
    simp only [Interval.before,Interval.after,Interval.contains,BitVec.ult_eq_decide,
      decide_eq_true_eq] at before after
    have bound : d.lo.toNat < d.hi.toNat := of_decide_eq_true active
    split at before <;> split at after <;>
      simp only [BitVec.lt_def,BitVec.le_def] at * <;> omega
  rename_i empty
  rw [ite_eq_right empty] at after
  exact False.elim (empty (decide_eq_true (Nat.lt_of_le_of_lt after.1 after.2)))

end M0.Runtime.FrameAllocator
