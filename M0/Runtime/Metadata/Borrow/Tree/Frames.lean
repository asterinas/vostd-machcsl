import M0.Runtime.Metadata.Borrow.Tree.Query

/-! The path of an already mapped leaf. Replacing an entry on this
path preserves all frame addresses. The updated contents can in
particular record a hardware change of the accessed or dirty bit. -/
namespace M0.Runtime.Metadata.Borrow.Tree
open MachCSL Allocation Captured

structure Frames (b : BootConfig) (m : Model) (va : PAddr) (t : Top) (u : Middle) (f : Leaf)
    : Prop where
  root : m = some t
  middle : t.get (index3 va) = some u
  last : u.get (index2 va) = some f
  p3 : Page b t.page
  p2 : Page b u.page
  p1 : Page b f.page

variable {b : BootConfig} {m : Model} {i va : PAddr} {t : Top} {u : Middle} {f : Leaf}
    {n : Nat} {content : Nat → PAddr}

theorem Uniform.framesAt (h : Uniform b n m content) {j : Nat} (prior : j < n)
    (route : Route b j va) : ∃ t u f, Frames b m va t u f := by
  have present := (h.low va).present.mpr ⟨j,prior,route.middle.symm⟩
  rw [Option.isSome_map] at present
  obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp present
  cases ht : m with
  | none => simp [ht,leaf,middle] at hf
  | some t =>
    cases hu : t.get (index3 va) with
    | none => simp [ht,leaf,middle,hu] at hf
    | some u =>
      have mid : middle m va = some u := by simp [middle,ht,hu]
      exact ⟨t,u,f,rfl,hu,by simpa [leaf,mid] using hf,
        h.top.page ht,(h.mid va).page mid,(h.low va).page hf⟩

theorem Uniform.frames (h : Uniform b n m content)
    (p : Plan b) (covered : Descriptor.covered b) (prior : i.toNat < n) :
    ∃ t u f, Frames b m (target b i) t u f :=
  h.framesAt prior (route p covered ((loopBound p.valid).mpr (Nat.lt_of_lt_of_le prior h.bound)))

namespace Frames

variable (path : Frames b m va t u f)
include path

theorem trail : Trail m va t u f :=
  ⟨by rw [path.root]; exact .existing t,
    by rw [path.middle]; exact .existing u,
    by rw [path.last]; exact .existing f⟩

theorem entry : lookup m va = f.get (index1 va) :=
  path.trail.oldEntry rfl

theorem putSame : putValue t u f va (f.get (index1 va)) = m :=
  (sameValue path.middle path.last).trans path.root.symm

theorem topPage (x : PAddr) :
    (putValue t u f va x).map Table.page = m.map Table.page := by
  rw [path.root]
  rfl

theorem middlePage (x q : PAddr) :
    (Tree.middle (putValue t u f va x) q).map Table.page = (Tree.middle m q).map Table.page := by
  rw [path.trail.middlePage]
  split
  · rename_i same
    rw [path.trail.oldMiddle,same,path.middle]
    rfl
  rfl

theorem leafPage (x q : PAddr) :
    (leaf (putValue t u f va x) q).map Table.page = (leaf m q).map Table.page := by
  rw [path.trail.leafPage]
  split
  · rename_i same
    obtain ⟨same3,same2⟩ := (parent_eq ..).mp same
    rw [path.trail.oldLeaf same3,same2,path.last]
    rfl
  rfl

end Frames

theorem Uniform.replace (h : Uniform b n m content) {j : Nat} (prior : j < n)
    (route : Route b j va) (path : Frames b m va t u f) (x : PAddr) :
    Uniform b n (putValue t u f va x) (setWord content j x) := by
  refine ⟨h.bound,?_,?_,?_,?_⟩
  · rw [path.topPage]
    exact h.top
  · intro q
    rw [path.middlePage]
    exact h.mid q
  · intro q
    rw [path.leafPage]
    exact h.low q
  intro q
  rw [path.trail.query,h.entries,route.leaf]
  unfold expected setWord
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

end M0.Runtime.Metadata.Borrow.Tree
