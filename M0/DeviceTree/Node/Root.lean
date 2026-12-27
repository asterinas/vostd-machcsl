import M0.DeviceTree.Node.Token

/-! A successful device tree walk must eventually close the root with
an empty name. This constrains the data at its opening token too. -/

namespace M0.Runtime.Node
open MachCSL Fdt

private def EmptyRoot : List Fdt.Node → Prop
  | [] => True
  | n :: ns => if ns.isEmpty then n.name = [] else EmptyRoot ns

private theorem walkRoot {dt : File} {h : Header} {tree : Tree} {fuel pos : Nat}
    {stack : List Fdt.Node} {t : PartialTree}
    (hw : walk dt h pos stack t fuel = some tree) : EmptyRoot stack := by
  induction fuel generalizing stack t pos with
  | zero => contradiction
  | succ fuel ih =>
    cases stack with
    | nil => trivial
    | cons n ns =>
      rw [walk] at hw
      obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
      split at hw
      · obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
        obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
        have ok := ih hw
        exact ok
      · obtain ⟨_, hc, hw⟩ := Option.bind_eq_some_iff.mp hw
        cases ns with
        | nil =>
          rw [Fdt.close] at hc
          obtain ⟨_, hg, _⟩ := Option.bind_eq_some_iff.mp hc
          unfold guard at hg
          split at hg
          · rename_i hn
            exact List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp hn).1
          contradiction
        | cons _ _ =>
          have ok := ih hw
          exact ok
      · obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
        obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
        obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
        obtain ⟨_, _, hw⟩ := Option.bind_eq_some_iff.mp hw
        have ok := ih hw
        cases ns <;> exact ok
      · exact ih hw
      · obtain ⟨_, hg, _⟩ := Option.bind_eq_some_iff.mp hw
        contradiction
      · contradiction

private theorem emptyCString {dt : File} {pos n : Nat}
    (h : cstr dt pos n = some []) : dt.byte pos = 0 := by
  cases n with
  | zero => contradiction
  | succ k =>
    rw [Fdt.cstr] at h
    dsimp only at h
    split at h
    · rename_i e
      exact beq_iff_eq.mp e
    obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
    contradiction

theorem emptyRootName {machine : MachineConfig} {dt : File} {pa : PAddr} {fw : Nat}
    (i : Input machine dt pa fw) (hn : NoLeadingNop dt) : dt.byte (Fdt.word dt 8 + 4) = 0 := by
  obtain ⟨tree, ht, _⟩ := Option.bind_eq_some_iff.mp i.decoded
  obtain ⟨h, hh, hw⟩ := Option.bind_eq_some_iff.mp ht
  have hs : h.start = Fdt.word dt 8 := by
    unfold Fdt.header at hh
    obtain ⟨_, _, hh⟩ := Option.bind_eq_some_iff.mp hh
    obtain ⟨_, _, hh⟩ := Option.bind_eq_some_iff.mp hh
    obtain ⟨_, _, hh⟩ := Option.bind_eq_some_iff.mp hh
    cases hh
    rfl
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
    have he : name = [] := walkRoot hw
    rw [he, hs] at hname
    exact emptyCString hname
    all_goals simp

end M0.Runtime.Node
