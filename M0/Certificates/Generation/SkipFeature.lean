import M0.Certificates.Generation.SelectedParts
import M0.Certificates.Family.Queries.SkipFeature.Chain

/-! At direct parser calls derive the continuation from the subtree or
property contract. Only materialize cuts at checked batch boundaries.
Layouts outside these contracts can still use ordinary checked blocks. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature
open MachCSL Feature Feature.Mixed

deriving instance Lean.ToExpr for Op
deriving instance Lean.ToExpr for Usable.Status
deriving instance Lean.ToExpr for Usable.Mode
deriving instance Lean.ToExpr for Usable.Profile
deriving instance Lean.ToExpr for Usable.Source
deriving instance Lean.ToExpr for Usable.Route
deriving instance Lean.ToExpr for Walk.Edge
deriving instance Lean.ToExpr for Phase
deriving instance Lean.ToExpr for Step
deriving instance Lean.ToExpr for Plan

open private M0.Runtime.Reloc.Feature.Mixed.Selected.refinePieces
  from M0.Certificates.Generation.SelectedParts

private abbrev Actions := Array (Phase × Cut)

/-- Close a batch after eight primitive operations or a whole call
that crosses that threshold. Never split a call at an internal entry. -/
private def pack (actions : Actions) (limit : Option Nat) : Array Step := Id.run do
  let mut acc : Array Step := #[]
  let mut ops : Array Phase := #[]
  let mut endAt : Option Cut := none
  let mut total := 0
  let mut work := 0
  for (op,t) in actions do
    let n := op.ordinaryBlocks
    if work ≥ 8 || total+n > limit.getD 600 then
      if let some q := endAt then
        acc := acc.push (.piece ops.toList q)
        ops := #[]
        total := 0
        work := 0
    ops := ops.push op
    total := total+n
    work := work+op.ops.length
    endAt := some t
  if let some q := endAt then
    acc := acc.push (.piece ops.toList q)
  return acc

private def blocks (img : Image) (src : File) (limit : Option Nat)
    (c : Cut) (xs : Pieces) : Except String Actions := do
  let parts ← match limit with
    | none => pure xs
    | some max => M0.Runtime.Reloc.Feature.Mixed.Selected.refinePieces img src max c xs
  return parts.toArray.map fun (n,t) => (.op (.blocks n),t)

private def byteSite (pc : PAddr) :=
  pc == KA.memcmp || pc == Delimiter.start || pc == (ByteScan.Loop.split 0).start ||
    pc == (ByteScan.Loop.head 0).start || pc == (ByteScan.Loop.finishAligned 0).start

private def parserSite (pc : PAddr) :=
  (Walk.edge pc).isSome || pc == Walk.start || pc == Walk.resume || pc == KA.nodeString || pc == KA.skipNode ||
    pc == KA.usableHarts || pc == KA.nodeProperty || pc == KA.cpuProperty || byteSite pc

private def between (img : Image) (src : File) (limit : Option Nat) (structural : Bool)
    (start : Cut) (probe : Bool) : Except String (Array Step × Cut) := do
  let rule := Segments.names src (Feature.data img src) (mask := probeMask src)
  let finish := if probe then Isa.entry else Feature.stop
  let done := fun pc => probe && (pc == Scan.listEntry || pc == Feature.stop)
  let mut steps : Actions := #[]
  let mut c := start
  for _ in [:proposalBudget src.size] do
    let (xs,atCall) ← traceTo rule c finish false
      (alternative := fun pc => done pc || (structural && parserSite pc))
    steps := steps ++ (← blocks img src limit c xs)
    if !parserSite atCall.pc then
      return (pack steps limit,atCall)
    -- A caller outside a loop contract may still use individual
    -- parser calls after an ordinary checked block.
    let fallback := fun _ : Unit =>
      (Op.blocks 1).next img src atCall |>.map (Phase.op (.blocks 1),·)
    let action? := if let some edge := Walk.edge atCall.pc then
        match edge.run img src atCall with
        | some t => some (Phase.resume edge,t)
        | none => fallback ()
      else if atCall.pc == KA.usableHarts then
        match Usable.dispatch img src atCall with
        | some (route,t) => some (Phase.usable route,t)
        | none => fallback ()
      else if atCall.pc == Walk.start then
        match Walk.step src atCall with
        | some t => some (Phase.op .walk,t)
        | none => fallback ()
      else if atCall.pc == KA.nodeString then
        match PropertyText.read src atCall with
        | some t => some (Phase.op .readText,t)
        | none => fallback ()
      else if atCall.pc == Walk.resume then
        match Delimiter.classify (probeMask src) (Feature.data img src) atCall with
        | some (route,t) => some (Phase.op (.child route),t)
        | none =>
          match Delimiter.Wide.classify img src atCall with
          | some (route,t) => some (Phase.wide route,t)
          | none => fallback ()
      else if byteSite atCall.pc then
        match Op.bytes.next img src atCall with
        | some t => some (Phase.op .bytes,t)
        | none => fallback ()
      else if atCall.pc == KA.cpuProperty then
        match Lookup.invoke img src atCall with
        | some (n,t) => some (Phase.op (.query n),t)
        | none => fallback ()
      else if atCall.pc == KA.skipNode then
        (extension.resume src atCall).map fun t => (Phase.op .skip,t)
      else (property src atCall).map fun t => (Phase.op .parse,t)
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
