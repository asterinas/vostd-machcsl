import M0.Certificates.Family.Queries.Segments.Proof

/-! Run a checked dispatcher to a caller-specified PC. Count one unit
of fuel per accepted segment or ordinary block. The exact machine
block count is derived and unrelated to the number of segments. -/
namespace M0.Runtime.Reloc.Family.Queries.Segments
open MachCSL

structure Cost where
  blocks : Nat
  ordinary : Nat
  calls : Nat

variable [Stack.Window] {h : Mask} {d : Data} (r : Rule h d)

def reach (stop : PAddr) : Nat → PAddr → Model → Option (Cost × Cut)
  | 0, _, _ => none
  | fuel+1, pc, s =>
    if pc == stop then some (⟨0,0,0⟩,Cut.freeze pc s)
    else match r.apply pc s with
    | some (k,t) => do
      let (cost,u) ← reach stop fuel t.pc t.model
      return (⟨k+cost.blocks,cost.ordinary,cost.calls+1⟩,u)
    | none => do
      let (q,v) ← Family.step h d pc s
      let (cost,u) ← reach stop fuel q v
      return (⟨cost.blocks+1,cost.ordinary+1,cost.calls⟩,u)

theorem reached {stop pc : PAddr} {fuel : Nat} {s : Model} {cost : Cost} {out : Cut}
    (hit : reach r stop fuel pc s = some (cost,out)) :
    out.pc = stop ∧ (Family.run h d pc s cost.blocks).map
      (fun q => Cut.freeze q.1 q.2) = some out := by
  induction fuel generalizing pc s cost out with
  | zero => contradiction
  | succ fuel ih =>
    rw [reach] at hit
    split at hit
    · rename_i stopAt
      cases hit
      exact ⟨eq_of_beq stopAt,rfl⟩
    split at hit
    · rename_i k t seg
      obtain ⟨⟨n,u⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp hit
      cases eq
      obtain ⟨done,path⟩ := ih tail
      have lead := r.sound seg
      rw [Family.advance,Cut.thaw] at lead
      obtain ⟨⟨q,v⟩,first,eq⟩ := Option.map_eq_some_iff.mp lead
      change Family.run h d pc s k = some (q,v) at first
      subst t
      rw [Cut.thaw] at path
      refine ⟨done,?_⟩
      rw [run_split,first,Option.bind_some]
      exact path
    · obtain ⟨⟨q,v⟩,first,rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨⟨n,u⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨done,path⟩ := ih tail
      refine ⟨done,?_⟩
      rw [Family.run,first,Option.bind_some]
      exact path

end M0.Runtime.Reloc.Family.Queries.Segments
