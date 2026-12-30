import M0.Certificates.Family.Queries.Cost

/-! Allow any checked search segment to replace a sequence of guarded
blocks. No assumption on the shape or length of the surrounding tree
is needed. A proposed segment cannot cross a caller's requested cut. -/
namespace M0.Runtime.Reloc.Family.Queries.Segments
open MachCSL

variable [Stack.Window] {h : Mask} {d : Data}

structure Rule (h : Mask) (d : Data) where
  apply : PAddr → Model → Option (Nat × Cut)
  sound : ∀ {pc s n q}, apply pc s = some (n,q) →
    Family.advance h d (Cut.freeze pc s) n = some q

/-- If the segment crosses the next cut, stop looking for the
same terminator at every byte of the unshared prefix. -/
inductive Fit where
  | absent
  | crosses
  | within (n : Nat) (target : Cut)

def Rule.fit (r : Rule h d) (pc : PAddr) (s : Model) (left : Nat) : Fit :=
  match r.apply pc s with
  | none => .absent
  | some (n,q) => if n ≤ left then .within n q else .crosses

/-- The fuel bounds attempts to share work. Running out of fuel, missing
a rule or ending inside a segment preserves the original interpreter. -/
def run (r : Rule h d) : Nat → PAddr → Model → Nat → Option (PAddr × Model)
  | 0, pc, s, n => Family.run h d pc s n
  | _+1, pc, s, 0 => some (pc,s)
  | fuel+1, pc, s, n+1 =>
    match r.fit pc s (n+1) with
    | .within k q => run r fuel q.pc q.model (n+1-k)
    | .crosses => Family.run h d pc s (n+1)
    | .absent => (Family.step h d pc s).bind fun q => run r fuel q.1 q.2 n

def advance (r : Rule h d) (c : Cut) (n : Nat) : Option Cut :=
  (run r n c.pc c.model n).map fun (pc,s) => Cut.freeze pc s

end M0.Runtime.Reloc.Family.Queries.Segments
