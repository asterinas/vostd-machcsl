import M0.Certificates.Generation.SelectedParts
import M0.Certificates.Family.Queries.SkipFeature.Chain

/-! At direct parser calls derive the continuation from the subtree or
property contract. Only materialize cuts at checked batch boundaries.
Layouts outside either contract can still use ordinary checked blocks. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature
open MachCSL Feature Feature.Mixed

deriving instance Lean.ToExpr for Op
deriving instance Lean.ToExpr for Step
deriving instance Lean.ToExpr for Plan

open private M0.Runtime.Reloc.Feature.Mixed.Selected.refinePieces
  from M0.Certificates.Generation.SelectedParts

private abbrev Actions := Array (Op × Cut)

/-- Bound both the number of parser calls and the ordinary block count
per kernel reduction. The intermediate cuts are discarded. -/
private def pack (actions : Actions) (limit : Option Nat) : Array Step := Id.run do
  let mut acc : Array Step := #[]
  let mut ops : Array Op := #[]
  let mut endAt : Option Cut := none
  let mut total := 0
  for (op,t) in actions do
    let n := match op with | .blocks n => n | _ => 0
    if ops.size ≥ 8 || total+n > limit.getD 600 then
      if let some q := endAt then
        acc := acc.push (.piece ops.toList q)
        ops := #[]
        total := 0
    ops := ops.push op
    total := total+n
    endAt := some t
  if let some q := endAt then
    acc := acc.push (.piece ops.toList q)
  return acc

private def blocks (img : Image) (src : File) (limit : Option Nat)
    (c : Cut) (xs : Pieces) : Except String Actions := do
  let parts ← match limit with
    | none => pure xs
    | some max => M0.Runtime.Reloc.Feature.Mixed.Selected.refinePieces img src max c xs
  return parts.toArray.map fun (n,t) => (.blocks n,t)

private def between (img : Image) (src : File) (limit : Option Nat) (structural : Bool)
    (start : Cut) (probe : Bool) : Except String (Array Step × Cut) := do
  let rule := Segments.names src (Feature.data img src) (mask := probeMask src)
  let finish := if probe then Isa.entry else Feature.stop
  let done := fun pc => probe && (pc == Scan.listEntry || pc == Feature.stop)
  let mut steps : Actions := #[]
  let mut c := start
  for _ in [:proposalBudget src.size] do
    let (xs,atCall) ← traceTo rule c finish false
      (alternative := fun pc => done pc || (structural && (pc == KA.skipNode || pc == KA.nodeProperty)))
    steps := steps ++ (← blocks img src limit c xs)
    if atCall.pc != KA.skipNode && atCall.pc != KA.nodeProperty then
      return (pack steps limit,atCall)
    let action? := if atCall.pc == KA.skipNode then
        (extension.resume src atCall).map fun t => (Op.skip,t)
      else (property src atCall).map fun t => (Op.parse,t)
    let some action := action? | do
      let (rest,exit) ← traceTo rule atCall finish false (alternative := done)
      return (pack (steps ++ (← blocks img src limit atCall rest)) limit,exit)
    steps := steps.push action
    c := action.2
  throw "extension iterator proposal exhausted"

private def search (img : Image) (src : File) (pool : Array Scan) (first : Cut)
    (limit : Option Nat) (structural : Bool) : Except String Plan := do
  let (book,visits,tail,masks) ← Selected.search img src pool first (between img src limit structural)
  let mut actions := #[]
  for (path,ref) in visits do
    actions := (actions ++ path).push (.scan ref)
  return ⟨book,(actions ++ tail).toList,masks⟩

def propose (img : Image) (src : File) (pool : Array Scan) (first : Cut)
    (limit : Option Nat := none) : Except String Plan :=
  match search img src pool first limit true with
  | .ok p => .ok p
  | .error _ => search img src pool first limit false

end M0.Runtime.Reloc.Family.Queries.SkipFeature
