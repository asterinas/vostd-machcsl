import M0.Certificates.Family.Invariant
import M0.Certificates.Family.Counter

/-! A shared prefix and one pair of local branches per CPU slot.
The guard exposes only the status payload of the current slot. -/

namespace M0.Runtime.Reloc.Feature
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

open Family

def branchMask (src : File) (pos : Nat) (width : StatusWidth := .usual) : Mask :=
  { scanMask src with fields := (scanMask src).fields.filter (fun p => decide (p ≠ ⟨pos,width.size⟩)) }

def paint (src : File) (pos : Nat) (enabled : Bool) (width : StatusWidth := .usual) : File :=
  Edit.write src pos width.size (width.value enabled)

def hit (src dt : File) (pos : Nat) (enabled : Bool) (width : StatusWidth := .usual) : Bool :=
  let sample := paint src pos enabled width
  (List.range width.size).all fun j => sample.byte (pos+j) == dt.byte (pos+j)

structure Round where
  pos : Nat
  skip : Pieces
  probe : Pieces
  resume : Cut
  back : Pieces
  out : Cut

structure Plan where
  before : Pieces
  entry : Cut
  rounds : List Round

def update (img : Image) (src : File) (a b : Cut) (seen : Bool) : Bool :=
  match Family.advance (scanMask src) (data img src) (invariant a seen) 1 with
  | none => false
  | some u => (Counter.nextCut img src u).any fun t => covers t (invariant b true)

/-- Both status branches must establish the same predicate. At a loop
boundary we need a common state for the next round. At the return we
only need the architectural observations in Final. -/
def Round.checkVia (img : Image) (src : File) (c : Cut) (r : Round)
    (probeResult post : Cut → Prop) (width : StatusWidth := .usual) : Prop :=
  40 ≤ r.pos ∧
  checked (branchMask src r.pos width) (framed img (paint src r.pos false width))
    post c r.skip ∧
  checked (branchMask src r.pos width) (framed img (paint src r.pos true width))
    probeResult c r.probe ∧
  checked (scanMask src) (framed img src) post r.resume r.back

def Round.check (img : Image) (src : File) (c : Cut) (r : Round)
    (post : Cut → Prop) : Prop :=
  r.checkVia img src c
    (fun t => (update img src t r.resume false && update img src t r.resume true) = true) post

def Round.valid (img : Image) (src : File) (c : Cut) (r : Round) : Prop :=
  r.check img src c (fun t => covers t r.out = true)

inductive Loop (img : Image) (src : File) : Cut → List Round → Prop where
  | done {c} (post : Final (invariant c true)) : Loop img src c []
  | step {c r rs} (head : Round.valid img src c r) (tail : Loop img src r.out rs) :
      Loop img src c (r :: rs)
  | last {c r} (head : Round.check img src c r (fun t => Final (invariant t true))) :
      Loop img src c [r]

def Plan.valid (img : Image) (src : File) (p : Plan) : Prop :=
  checked (scanMask src) (data img src) (fun t => covers t (invariant p.entry false) = true)
    start p.before ∧ Loop img src p.entry p.rounds

def Round.enabled (src dt : File) (r : Round) := hit src dt r.pos true

def Round.supports (src dt : File) (r : Round) :=
  r.enabled src dt || hit src dt r.pos false

def Round.blocks (src dt : File) (r : Round) :=
  if r.enabled src dt then length r.probe + 4 + length r.back else length r.skip

def Plan.blocks (src dt : File) (p : Plan) :=
  length p.before + (p.rounds.map (Round.blocks src dt)).sum

def Plan.supports (src dt : File) (p : Plan) :=
  p.rounds.all (Round.supports src dt) && p.rounds.any (Round.enabled src dt)

end M0.Runtime.Reloc.Feature
