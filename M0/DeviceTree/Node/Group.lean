import M0.DeviceTree.Node.Item

/-! Describe exactly the contiguous group of properties at a DTB cursor.
The purely structural relation and its end position are derived from
successful FDT parsing. No machine state or execution predicate occurs
in this derivation. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 5500000
set_option maxRecDepth 65536

/-- Reachability by repeatedly skipping a well-bounded property. -/
inductive Reaches (dt : File) : Nat → Nat → Prop
  | here (j : Nat) : Reaches dt j j
  | step {j k : Nat} {key : Fdt.Name} (item : Item dt j key)
      (tail : Reaches dt (afterItem dt j) k) : Reaches dt j k

/-- A property group ends before a begin-node, end-node or NOP. -/
inductive Group (dt : File) : Nat → Nat → Prop
  | stop {j : Nat} (room : j + 4 ≤ Fdt.word dt 36)
      (tag : token dt j = 1 ∨ token dt j = 2 ∨ token dt j = 4) : Group dt j j
  | step {j k : Nat} {key : Fdt.Name} (item : Item dt j key)
      (tail : Group dt (afterItem dt j) k) : Group dt j k

variable {dt : File} {j k : Nat}
theorem Group.room (h : Group dt j k) : j + 4 ≤ Fdt.word dt 36 := by
  cases h with
  | stop l _ => exact l
  | step item _ =>
    have := item.fits
    unfold afterItem at this
    omega

theorem Group.last (h : Group dt j k) :
    k + 4 ≤ Fdt.word dt 36 ∧ (token dt k = 1 ∨ token dt k = 2 ∨ token dt k = 4) := by
  induction h with
  | stop l t => exact ⟨l,t⟩
  | step _ _ ih => exact ih

theorem Group.unique {n : Nat} (h : Group dt j k) (p : Group dt j n) : k = n := by
  induction h with
  | stop _ t =>
    cases p with
    | stop => rfl
    | step item _ => have := item.tag; omega
  | step item _ ih =>
    cases p with
    | stop _ t => have := item.tag; omega
    | step _ rest => exact ih rest

section
open Fdt
theorem ofWalk {h : Header} {tree : Tree} {fuel : Nat} {node : Fdt.Node} {stack : List Fdt.Node}
    {t : PartialTree} (hs : h.start = word dt 8) (he : h.stop = word dt 8 + word dt 36)
    (hz : h.stringsEnd = h.strings + word dt 32) (ht : h.strings = word dt 12)
    (a : h.start % 4 = 0) (al : j % 4 = 0)
    (hw : walk dt h (h.start + j) (node :: stack) t fuel = some tree) :
    ∃ k, Group dt j k := by
  induction fuel generalizing j node with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk] at hw
    obtain ⟨_,hg,hw⟩ := Option.bind_eq_some_iff.mp hw
    have enough : j+4 ≤ word dt 36 := by
      unfold guard at hg
      split at hg
      · omega
      contradiction
    rw [hs] at hw
    split at hw
    · rename_i h
      exact ⟨_,.stop enough (.inl h)⟩
    · rename_i h
      exact ⟨_,.stop enough (.inr (.inl h))⟩
    · rename_i tag
      obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨_,hg,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨key,hk,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      have aligned : align4 (word dt 8 + j + 12 + word dt (word dt 8 + j + 4)) =
          h.start + afterItem dt j := by
        simp only [afterItem, count, token, align4, Nat.add_assoc]
        omega
      have again : afterItem dt j % 4 = 0 := by unfold afterItem align4; omega
      rw [aligned] at hw
      obtain ⟨k,q⟩ := ih again hw
      have fits := q.room
      unfold guard at hg
      split at hg
      · rename_i hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.add_assoc] at hp
        refine ⟨k, .step (key := key) ⟨tag, by omega, ?_, ?_⟩ q⟩
        · unfold keyOff token
          omega
        simp only [hz, ht, Nat.add_assoc, Nat.add_sub_add_left] at hk
        exact hk
      contradiction
    · rename_i h
      exact ⟨_,.stop enough (.inr (.inr h))⟩
    · obtain ⟨_, hg, _⟩ := Option.bind_eq_some_iff.mp hw
      contradiction
    · contradiction
end

end M0.Runtime.Node.Property
