import M0.Runtime.Metadata.Scan.Follows
import M0.Runtime.FrameAllocator.Schedule.Model

/-! The machine selects the left side first. At most two inner
slots belong to a given outer side. A replay continues at the first
nonempty slot in the remaining suffix, without inspecting earlier ones. -/
namespace M0.Runtime.FrameAllocator.Iterator
open MachCSL Metadata
open Scan (Interval Side)

variable (p : Pair) (d : Interval) {x : Item} {xs : List Item}

theorem mem_bySide (k : Side) :
    x ∈ bySide p d k ↔ x.outer = k ∧ (p.get k).nonempty = true ∧ (piece p d x).nonempty = true := by
  obtain ⟨a,b⟩ := x
  unfold bySide
  split <;> cases b <;> simp_all

theorem mem_visits :
    x ∈ visits p d ↔ (p.get x.outer).nonempty = true ∧ (piece p d x).nonempty = true := by
  rw [visits,List.mem_append,mem_bySide,mem_bySide]
  cases x.outer <;> simp

theorem bySide_head (k : Side) : (bySide p d k).head? = row p d k := by
  unfold bySide row
  split
  · cases h : (nested p d k).left.nonempty <;> cases g : (nested p d k).right.nonempty <;>
      simp [piece,Pair.get,Pair.select,h,g]
  rfl

theorem visits_head : (visits p d).head? = seek p d none := by
  rw [visits,List.head?_append,bySide_head,bySide_head,seek]

private theorem prependSide (k : Side) (after : seek p d (some k) = xs.head?)
    (rest : Scan.Follows (successor p d) xs) :
    Scan.Follows (successor p d) (bySide p d k ++ xs) := by
  rw [bySide]
  split
  · apply Scan.Follows.pair _ _ _ _ _ rest
    · cases eq : (nested p d k).right.nonempty <;>
        simp [successor,Pair.poll,piece,Pair.get,eq,after]
    simp [successor,Pair.poll,after]
  exact rest

theorem successor_eq (suf : (x::xs) <:+ visits p d) : successor p d x = xs.head? := by
  have done := Scan.Follows.nil (successor p d)
  have right := prependSide p d .right rfl done
  rw [List.append_nil] at right
  exact prependSide p d .left (bySide_head p d .right).symm right suf

end M0.Runtime.FrameAllocator.Iterator
