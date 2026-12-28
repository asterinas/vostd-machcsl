import M0.DeviceTree.Node.Group

/-! A successful structural parse after the root group guarantees
the first child's name is NUL-terminated within that same block. -/

namespace M0.Runtime.Node.Descendant
open MachCSL M0.Runtime.Node.Property Fdt
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def childName (dt : File) (j : Nat) :=
  cstr dt (word dt 8 + (j+4)) (word dt 36 - (j+4))

theorem walkChild {dt : File} {h : Header} {tree : Tree} {fuel : Nat} {node : Fdt.Node}
    {stack : List Fdt.Node} {t : PartialTree} {j k : Nat}
    (hs : h.start = word dt 8) (he : h.stop = word dt 8 + word dt 36)
    (a : h.start % 4 = 0) (al : j % 4 = 0)
    (hw : walk dt h (h.start + j) (node :: stack) t fuel = some tree)
    (g : Group dt j k) (tag : token dt k = 1) : ∃ key, childName dt k = some key := by
  induction g generalizing fuel node with
  | stop =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [walk] at hw
      obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      unfold token at tag
      rw [hs,tag] at hw
      obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨key,hk,_⟩ := Option.bind_eq_some_iff.mp hw
      simp only [he,Nat.add_assoc,Nat.add_sub_add_left] at hk
      exact ⟨key,hk⟩
  | @step j k key item tail ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [walk] at hw
      obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      have t3 : word dt (word dt 8 + j) = 3 := item.tag
      rw [hs,t3] at hw
      obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨_,_,hw⟩ := Option.bind_eq_some_iff.mp hw
      have aligned : align4 (word dt 8 + j + 12 + word dt (word dt 8 + j + 4)) =
          h.start + afterItem dt j := by
        simp only [afterItem, count, token, align4, Nat.add_assoc]
        omega
      have again : afterItem dt j % 4 = 0 := by unfold afterItem align4; omega
      rw [aligned] at hw
      exact ih again hw tag

theorem nameExists {machine : MachineConfig} {dt : File} {pa : PAddr} {fw k : Nat}
    (i : Input machine dt pa fw) (hn : NoLeadingNop dt) (g : Group dt 8 k)
    (tag : token dt k = 1) : ∃ key, childName dt k = some key := by
  obtain ⟨_,_,_,hs,he,_,_,a,_,hw⟩ := rootWalk i hn
  exact walkChild hs he a (by decide) hw g tag

end M0.Runtime.Node.Descendant
