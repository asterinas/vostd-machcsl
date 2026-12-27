import M0.DeviceTree.Node.Root

/-! Invert the specification's walk at the first token inside the
root. The alignment and the size of the structure block follow from
the decoded header. No assumptions about property order are needed. -/

namespace M0.Runtime.Node
open MachCSL Fdt

structure First (dt : File) : Prop where
  space : 12 ≤ word dt 36
  token : let x := word dt (word dt 8 + 8)
          x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4
  prop : word dt (word dt 8 + 8) = 3 →
    20 + word dt (word dt 8 + 12) ≤ word dt 36 ∧
    word dt (word dt 8 + 16) < word dt 32 ∧
    word dt 12 + word dt 32 ≤ dt.size ∧
    20 + align4 (word dt (word dt 8 + 12)) ≤ word dt 36 ∧
    ∃ key, cstr dt (word dt 12 + word dt (word dt 8 + 16))
      (word dt 32 - word dt (word dt 8 + 16)) = some key

private theorem child {dt : File} {h : Header} {tree : Tree} {fuel : Nat}
    (hs : h.start = word dt 8) (he : h.stop = word dt 8 + word dt 36)
    (hz : h.stringsEnd = h.strings + word dt 32) (ht : h.strings = word dt 12)
    (endOk : word dt 12 + word dt 32 ≤ dt.size)
    (hw : walk dt h (h.start + 8) [⟨[],[]⟩] {} fuel = some tree) : First dt := by
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    rw [walk] at hw
    obtain ⟨_, hg, hw⟩ := Option.bind_eq_some_iff.mp hw
    have enough : 12 ≤ word dt 36 := by
      unfold guard at hg
      split at hg
      · rename_i hp
        omega
      contradiction
    rw [hs] at hw
    split at hw
    · rename_i h
      exact ⟨enough, .inl h, by omega⟩
    · rename_i h
      exact ⟨enough, .inr (.inl h), by omega⟩
    · rename_i h
      refine ⟨enough, .inr (.inr (.inl h)), ?_⟩
      intro _
      obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨_, hg, hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨key, hk, hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
      have aligned : 20 + align4 (word dt (word dt 8 + 12)) ≤ word dt 36 := by
        cases fuel with
        | zero => contradiction
        | succ fuel =>
          rw [walk] at hw
          obtain ⟨_, guardOk, _⟩ := Option.bind_eq_some_iff.mp hw
          unfold guard at guardOk
          split at guardOk
          · rename_i active
            simp only [align4, Nat.add_assoc, Nat.reduceAdd] at active ⊢
            omega
          contradiction
      unfold guard at hg
      split at hg
      · rename_i hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.add_assoc, Nat.reduceAdd] at hp
        refine ⟨by omega, by omega, endOk, aligned, key, ?_⟩
        simp only [hz, ht, Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_add_left] at hk
        exact hk
      contradiction
    · rename_i h
      exact ⟨enough, .inr (.inr (.inr h)), by omega⟩
    · obtain ⟨_, hg, _⟩ := Option.bind_eq_some_iff.mp hw
      contradiction
    · contradiction

theorem rootWalk {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (hn : NoLeadingNop dt) :
    ∃ (h : Header) (tree : Tree) (fuel : Nat), h.start = word dt 8 ∧ h.stop = word dt 8 + word dt 36 ∧
      h.stringsEnd = h.strings + word dt 32 ∧ h.strings = word dt 12 ∧
      h.start % 4 = 0 ∧ word dt 12 + word dt 32 ≤ dt.size ∧
      walk dt h (h.start + 8) [⟨[],[]⟩] {} fuel = some tree := by
  obtain ⟨tree, ht, _⟩ := Option.bind_eq_some_iff.mp i.decoded
  obtain ⟨h, hh, hw⟩ := Option.bind_eq_some_iff.mp ht
  have fields : h.start = word dt 8 ∧ h.stop = word dt 8 + word dt 36 ∧
      h.stringsEnd = h.strings + word dt 32 ∧ h.strings = word dt 12 ∧
      h.start % 4 = 0 ∧ word dt 12 + word dt 32 ≤ dt.size := by
    unfold Fdt.header at hh
    obtain ⟨_, _, hh⟩ := Option.bind_eq_some_iff.mp hh
    obtain ⟨_, _, hh⟩ := Option.bind_eq_some_iff.mp hh
    obtain ⟨_, hg, hh⟩ := Option.bind_eq_some_iff.mp hh
    cases hh
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    unfold guard at hg
    split at hg
    · rename_i hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
      exact ⟨hp.1.1.2, hp.2⟩
    contradiction
  obtain ⟨hs, he, hz, addr, ha, endOk⟩ := fields
  have tok : Fdt.word dt h.start = 1 := by rw [hs]; exact (firstToken i).2.resolve_right hn
  generalize (h.stop - h.start)/4 = fuel at hw
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    rw [walk] at hw
    obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
    rw [tok] at hw
    obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨name, hname, hw⟩ := Option.bind_eq_some_iff.mp hw
    have empty : name = [] := by
      rw [hs] at hname
      generalize h.stop - (word dt 8 + 4) = k at hname
      cases k with
      | zero => contradiction
      | succ k =>
        rw [Fdt.cstr] at hname
        simp [emptyRootName i hn] at hname
        exact hname
    subst name
    have aligned : align4 (h.start + 5 + ([] : List Nat).length) = h.start + 8 := by
      simp only [align4, List.length_nil]
      omega
    rw [aligned] at hw
    exact ⟨h,tree,fuel,hs,he,hz,addr,ha,endOk,hw⟩
    all_goals simp

theorem firstChild {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (hn : NoLeadingNop dt) : First dt := by
  obtain ⟨_,_,_,hs,he,hz,addr,_,endOk,hw⟩ := rootWalk i hn
  exact child hs he hz addr endOk hw

end M0.Runtime.Node
