import M0.Runtime.Reloc.Family.Invariant
import M0.Runtime.Reloc.Family.Counter

/-! A shared prefix and one pair of local branches per CPU slot.
The guard exposes only the status payload of the current slot. -/

namespace M0.Runtime.Reloc.Feature
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

open Family

def branchMask (src : File) (pos : Nat) : Mask :=
  { scanMask src with fields := (scanMask src).fields.filter (fun p => decide (p ≠ ⟨pos,5⟩)) }

def paint (src : File) (pos : Nat) (enabled : Bool) : File :=
  Edit.write src pos 5 (if enabled then 0x6f6b617900 else 0x6661696c00)

def hit (src dt : File) (pos : Nat) (enabled : Bool) : Bool :=
  let sample := paint src pos enabled
  (List.range 5).all fun j => sample.byte (pos+j) == dt.byte (pos+j)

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

def Round.valid (img : Image) (src : File) (c : Cut) (r : Round) : Prop :=
  40 ≤ r.pos ∧
  checked (branchMask src r.pos) (framed img (paint src r.pos false))
    (fun t => covers t r.out = true) c r.skip ∧
  checked (branchMask src r.pos) (framed img (paint src r.pos true))
    (fun t => (update img src t r.resume false && update img src t r.resume true) = true) c r.probe ∧
  checked (scanMask src) (framed img src) (fun t => covers t r.out = true) r.resume r.back

def loop (img : Image) (src : File) (c : Cut) : List Round → Prop
  | [] => Final (invariant c true)
  | r::rs => r.valid img src c ∧ loop img src r.out rs

def Plan.valid (img : Image) (src : File) (p : Plan) : Prop :=
  checked (scanMask src) (data img src) (fun t => covers t (invariant p.entry false) = true)
    start p.before ∧ loop img src p.entry p.rounds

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
