import M0.Certificates.Family.Reuse
import M0.Certificates.Generation.Proposals
import M0.Certificates.Checks.ISA.Advance
import M0.Certificates.Checks.ISA.LeadApply

/-! Untrusted search for the boundaries of the compiled extension loop.
The kernel checks the proposed branch runs and both joins separately. -/

namespace M0.Runtime.Reloc.Feature
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

open Family

deriving instance Lean.ToExpr for Round
deriving instance Lean.ToExpr for Plan

def traceTo {d : Data} {h : Mask} (rule : Queries.Segments.Rule h d) (c : Cut) (endPC : PAddr)
    (mayStop : Bool) (nextCpu := false) (alternative : PAddr → Bool := fun _ => false) :
    Except String (Pieces × Cut) := do
  let mut pc := c.pc
  let mut s := c.model
  let mut pieces := #[]
  let mut n := 0
  for j in [:proposalBudget d.size] do
    if pc == endPC || alternative pc || (nextCpu && j > 0 && pc == KA.usableHarts) then
      let t := Cut.freeze pc s
      if n > 0 then pieces := pieces.push (n,t)
      return (pieces.toList,t)
    let some (blocks,dest,nextState) := proposedStep rule pc s | do
      if !mayStop then throw s!"cannot advance ISA branch at {pc}"
      let t := Cut.freeze pc s
      if n > 0 then pieces := pieces.push (n,t)
      return (pieces.toList,t)
    pc := dest
    s := nextState
    n := n + blocks
    if n ≥ 1200 then
      let cut := Cut.freeze pc s
      pieces := pieces.push (n,cut)
      s := cut.model
      n := 0
  throw s!"ISA branch search exhausted after {proposalBudget d.size} iterations"

/-- When the shape matches, one shared proof replaces the per-branch
search. The checked plan still names the exact target cut. -/
private def branch (a : Pattern.ISA.Arm) (img : Image) (dt : File) (guard : Mask)
    (c : Cut) (endPC : PAddr) (mayStop : Bool) : Except String (Pieces × Cut) :=
  match Pattern.ISA.tryArm a img dt guard c with
  | some (n,t) => .ok ([(n,t)],t)
  | none => traceTo (Queries.Segments.names dt (framed img dt) (mask := guard)) c endPC mayStop

def strip (c : Cut) : Cut :=
  { c with cells := c.cells.filter (fun x => x.pos + x.width ≤ 0x3cd8 || 0x3d00 ≤ x.pos) }

private def common (x y : Cut) : Cut :=
  { x with cells := x.cells.filter (fun c => decide (lookup c.pos c.width y.cells = some c.value)) }

private def resumeProbe (img : Image) (src : File) (tail : Cut) (pos : Nat) :
    Except String (Cut × Pieces × Cut) := do
  let guard := scanMask src
  let some updated := Family.advance guard (data img src) (invariant tail false) 1
    | throw s!"cannot compute extension intersection at {pos}"
  let some after := Counter.nextCut img src updated
    | throw s!"unsupported counter branch at {updated.pc}"
  let resume := strip after
  unless update img src tail resume false && update img src tail resume true do
    throw s!"inconsistent mask update at {pos}"
  let (back,right) ← branch .resume img src guard resume stop true
  return (resume,back,right)

def joinRound (left right : Cut) (pos : Nat) (last : Bool) : Except String Cut := do
  let out := common left right
  if last then
    unless decide (Final (invariant left true)) && decide (Final (invariant right true)) do
      throw s!"incomplete ISA exits at {pos}: {left.pc} vs {right.pc}"
  else
    unless covers left out && covers right out do
      throw s!"branch mismatch at {pos}: {left.pc} vs {right.pc}"
  return out

private def proposeRound (img : Image) (src : File) (c : Cut) (pos : Nat)
    (last : Bool) : Except String Round := do
  let mask := branchMask src pos
  let (skip,left) ← branch .disabled img (paint src pos false) mask c stop true
  let (probe,tail) ← branch .inspect img (paint src pos true) mask c (rv_pc% KA.extensionInit [590]) false
  let (resume,back,right) ← resumeProbe img src tail pos
  let out ← joinRound left right pos last
  return ⟨pos,skip,probe,resume,back,out⟩

def proposePlan (img : Image) (src : File) : Except String Plan := do
  let some tree := Fdt.parse src | throw "invalid CPU tree"
  let guard := scanMask src
  let (before,first) ← match Pattern.ISA.Lead.applyAt img src guard start with
    | some t => pure ([(Pattern.ISA.Lead.count (Pattern.ISA.Lead.form src),t)],t)
    | none => traceTo (Queries.Segments.names src (data img src) (mask := guard)) start stop true
  let entry := strip first
  unless covers first (invariant entry false) do throw "ISA seed masks missing"
  let mut c := entry
  let mut rounds := #[]
  let cpus := tree.children.filter (·.named "cpu")
  for node in cpus, i in [:cpus.length] do
    let some field := node.get "status" | throw "missing status"
    unless field.len == 5 do throw "expected a five-byte CPU status"
    let r ← proposeRound img src c field.off (i + 1 == cpus.length)
    rounds := rounds.push r
    c := r.out
  unless decide (Final (invariant c true)) do throw s!"incomplete ISA return at {c.pc}"
  return ⟨before,entry,rounds.toList⟩

def proposeLoop (img : Image) (src : File) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let plan ← match proposePlan img src with
    | .ok p => pure p
    | .error err => throwError "{err}"
  Lean.logInfo m!"ISA prefix {length plan.before} blocks, branch lengths {plan.rounds.map fun r =>
    (length r.skip, length r.probe + 4 + length r.back)}"
  return Lean.toExpr plan

macro "advance_isa_parts" : tactic =>
  `(tactic| (
    repeat' first
      | refine Pattern.ISA.push (by as_aux_lemma => kernel_rfl) ?_
      | refine Pattern.ISA.Lead.push (by as_aux_lemma => kernel_rfl) ?_
      | refine Family.push (by as_aux_lemma => kernel_rfl) ?_))

macro "check_isa_parts" : tactic =>
  `(tactic| (
    advance_isa_parts
    exact ⟨by kernel_rfl,by decide +kernel⟩))

macro "check_isa_round" : tactic =>
  `(tactic| (
    refine ⟨by decide +kernel,?_,?_,?_⟩
    all_goals check_isa_parts))

macro "check_isa_plan" : tactic =>
  `(tactic| (
    constructor
    · check_isa_parts
    repeat' first
      | apply Loop.last
        check_isa_round
      | refine Loop.step (by check_isa_round) ?_
      | exact Loop.done (by decide +kernel)))

deriving instance Lean.ToExpr for Evidence

def proposeEvidence (img : Image) (dt : File) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let ids := Canonical.offsets dt
  if Canonical.accepts img dt ids && (Canonical.plan dt ids).stable dt then
    Lean.logInfo m!"ISA proof from {ids.length} status offsets, no saved branch traces"
    return Lean.toExpr Evidence.derived
  if let .ok p := proposePlan img dt then
    if p.stable dt then
      Lean.logInfo m!"proposed ISA loop over {p.rounds.length} CPU slots"
      return Lean.toExpr (Evidence.shared p)
  let raw ← proposeCuts (Family.probeMask dt) (data img dt) start stop
    (Queries.Segments.names dt (data img dt) (mask := probeMask dt))
  return Lean.mkApp (Lean.mkConst ``Evidence.trace) raw

end M0.Runtime.Reloc.Feature
