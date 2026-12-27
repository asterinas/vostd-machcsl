import M0.Runtime.Reloc.Pattern.Sweep.Apply

/-! Compose adjacent CPU or core traversals. Four ordinary guarded blocks link
the end of one subtree to the next BEGIN_NODE. A failed attempt ends the
shared part without consuming any of the speculative link. -/
namespace M0.Runtime.Reloc.Pattern.Sweep
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536


variable [w : Stack.Window] {pick : Cut → SiteProof w} {dt : File} {h : Family.Mask} {d : Data}
  {c t z : Cut} {n m : Nat}

private theorem run_join {pc q r : PAddr} {s v u : Model}
    (first : Family.run h d pc s n = some (q,v))
    (rest : Family.run h d q v m = some (r,u)) :
    Family.run h d pc s (n+m) = some (r,u) := by
  induction n generalizing pc s with
  | zero => cases first; rwa [Nat.zero_add]
  | succ n ih =>
    rw [Family.run] at first
    obtain ⟨⟨_,_⟩,one,tail⟩ := Option.bind_eq_some_iff.mp first
    rw [Nat.succ_add,Family.run,one,Option.bind_some]
    exact ih tail

private theorem join (first : Family.advance h d c n = some t)
    (rest : Family.advance h d t m = some z) :
    Family.advance h d c (n+m) = some z := by
  unfold Family.advance at *
  obtain ⟨⟨pc,s⟩,one,rfl⟩ := Option.map_eq_some_iff.mp first
  rw [Cut.thaw] at rest
  obtain ⟨⟨_,_⟩,tail,rfl⟩ := Option.map_eq_some_iff.mp rest
  exact Option.map_eq_some_iff.mpr ⟨_,run_join one tail,rfl⟩

def series (pick : Cut → SiteProof w) (dt : File) (h : Family.Mask) (d : Data) :
    Nat → Cut → Option (Nat × Cut)
  | 0, _ => none
  | fuel+1, c => do
    let (n,t) ← applyAt pick dt h d c
    match (Family.advance h d t 4).bind (series pick dt h d fuel) with
    | some (m,z) => some (n+(4+m),z)
    | none => some (n,t)

theorem series_ok {fuel : Nat} (ok : series pick dt h d fuel c = some (n,t)) :
    Family.advance h d c n = some t := by
  induction fuel generalizing c n t with
  | zero => contradiction
  | succ fuel ih =>
    rw [series] at ok
    obtain ⟨⟨_,_⟩,one,hit⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at hit
    split at hit <;> rename_i link
    · obtain ⟨_,four,tail⟩ := Option.bind_eq_some_iff.mp link
      cases hit
      exact join (applyAt_ok one) (join four (ih tail))
    cases hit
    exact applyAt_ok one

/-- Fuel limits the amount of work proposed at once. It does not
constrain the node count, as another segment can follow. -/
def batchSize : Nat := 8

def propose (pick : Cut → SiteProof w) (dt : File) (h : Family.Mask) (d : Data)
    (pc : PAddr) (s : Model) : Option (Nat × Cut) :=
  if pc == startPC then series pick dt h d batchSize (Cut.freeze pc s) else none

def advance (pick : Cut → SiteProof w) (dt : File) (h : Family.Mask) (d : Data)
    (c : Cut) (n : Nat) : Option Cut :=
  if c.pc == startPC && 81 ≤ n then
    match series pick dt h d batchSize c with
    | some (m,t) => if n = m then some t else Family.advance h d c n
    | none => Family.advance h d c n
  else Family.advance h d c n

theorem advance_eq (pick : Cut → SiteProof w) (dt : File) (h : Family.Mask) (d : Data)
    (c : Cut) (n : Nat) : advance pick dt h d c n = Family.advance h d c n := by
  unfold advance
  split <;> try rfl
  split <;> try rfl
  rename_i m t hit
  split
  · subst n
    exact (series_ok hit).symm
  rfl

theorem push {post : Cut → Prop} {xs : List (Nat × Cut)}
    (eq : advance pick dt h d c n = some t) (tail : Family.checked h d post t xs) :
    Family.checked h d post c ((n,t)::xs) := by
  rw [advance_eq] at eq
  exact Family.push eq tail

end M0.Runtime.Reloc.Pattern.Sweep
