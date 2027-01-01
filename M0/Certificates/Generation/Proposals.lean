import M0.DeviceTree.CPU.Boot
import M0.DeviceTree.Arguments.Diagnostic
import M0.Certificates.Checks
import M0.Certificates.Checks.Search
import M0.Certificates.Generation.File
import M0.Certificates.Generation.ChildShape
import M0.Certificates.Generation.SkipShape
import M0.Certificates.Checks.LookupShape.Link
import M0.Certificates.Family.Queries.Segments.Link
import Lean

/-! Propose a CPU schedule from the verified iterator pattern or by
following the linked iterator. Return PCs, cursor offsets, name lengths
and step counts are checked again by Route.valid. -/

namespace M0.Runtime.Reloc
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

/-- Fuel for the untrusted search only. Retain the original minimum
for small files and allow longer walks through larger CPU subtrees.
Every reported length is checked independently of this heuristic. -/
def proposalBudget (bytes : Nat) := max 200000 (32 * bytes)

open Family.Queries

/-- Use the same rule during proposal and kernel checking. A miss
advances one machine block. Only child cursor discovery uses the
unguarded dispatcher for its tentative witness. -/
def proposedStep [Stack.Window] {mask : Family.Mask} {d : Data}
    (r : Segments.Rule mask d) (pc : PAddr) (s : Model)
    (plain := Family.step mask d) : Option (Nat × PAddr × Model) := do
  match r.apply pc s with
  | some (n,t) => guard (0 < n); return (n,t.pc,t.model)
  | none =>
    let (p,t) ← plain pc s
    return (1,p,t)

namespace Child.Route

open Allocation Allocation.Processors Node.Cpus

/-- This bounded search is only used to propose witnesses. The proof
checks the exact run without assuming that this search succeeds. -/
private def untilReturn {mask : Family.Mask} {d : Data}
    (r : Segments.Rule mask d) (entry stop : PAddr) (initial : Model)
    (budget : Nat) : Option (Nat × Model) := do
  let mut pc := entry
  let mut s := initial
  let mut total := 0
  for _ in [:budget] do
    let (n,nextPC,t) ← proposedStep r pc s (Reloc.step program d)
    total := total+n
    guard (total ≤ budget)
    if nextPC == stop then return (total,t)
    pc := nextPC
    s := t
  none

private def cursor (dt : File) (t : Model) (slot : Nat) : Option Nat := do
  let some (.ptr k) := Reloc.lookup slot 8 t.cells | none
  guard (Fdt.word dt 8 ≤ k.toNat)
  return k.toNat - Fdt.word dt 8

/-- Reuse the ordinary iterator proposal when the entry call is
already known from a structural lookup, without rerunning /cpus. -/
def proposeChildren (img : Image) (dt : File) (parent start : Nat)
    (budget := proposalBudget dt.size) (cached : Array Pattern.ChildShape := #[]) :
    Option Schedule := do
  let tree ← Fdt.parse dt
  let ro := roBytes img
  let mut pos := start
  let mut children := #[]
  let mut shapes := cached
  for node in tree.children do
    let kind := if node.named "cpu" then Kind.cpu (Fdt.hartId dt node).isSome else Kind.topology
    let f := counting children.isEmpty
    let step : Step := ⟨parent,pos,0,node.name.length,0⟩
    let candidate := match kind with
      | .topology => Pattern.Topology.candidate dt step
      | .cpu _ =>
        let n := ((Pattern.Form.ofLength step.length).map Pattern.Form.blocks).getD 0
        {step with stop := Family.Queries.nextChild dt pos, blocks := n}
    let first := children.isEmpty
    let (nextStep,extra) ←
      if candidate.blocks ≤ budget && Pattern.shared img dt first candidate then
        some (candidate,none)
      else if let some x := shapes.find? (fun x =>
          x.blocks ≤ budget && x.matchStep img dt first step) then
        some (x.candidate step,none)
      else do
        let (n,u) ← untilReturn (Segments.names dt (raw dt ro (writable f)))
          KA.fdtChild f.ret
          (Child.start f step dt) budget
        let step := {step with stop := ← cursor dt u f.cursor,blocks := n}
        pure (step,(Pattern.ChildShape.generate img dt first step).toOption)
    guard (pos < nextStep.stop)
    if let some x := extra then shapes := shapes.push x
    children := children.push (Item.mk nextStep kind)
    pos := nextStep.stop
  return ⟨parent,start,children.toList⟩

def propose (img : Image) (dt : File) (budget := proposalBudget dt.size)
    (cached : Array Pattern.ChildShape := #[])
    (lookups : Array Pattern.LookupShape := #[]) : Option Route := do
  let ro := roBytes img
  let p := Family.Queries.parent dt
  let first := Family.Queries.firstChild dt
  let (blocks,parent,start) ←
    if Pattern.Search.count ≤ budget && Pattern.Search.fits img dt p first Pattern.Search.count then
      some (Pattern.Search.count,p,first)
    else if let some x := lookups.find? (fun x =>
        x.blocks ≤ budget && x.cpus img dt p first x.blocks) then
      some (x.blocks,p,first)
    else do
      let (n,t) ← untilReturn (Segments.names dt (Enter.data dt ro))
        KA.cpus Buffer.startPC Enter.initial budget
      pure (n,← cursor dt t 0x3d88,← cursor dt t 0x3d60)
  return ⟨blocks,← proposeChildren img dt parent start budget cached⟩

end Child.Route

open Lean

def proposeRoute (img : Image) (dt : File) (cached : Array Pattern.ChildShape := #[])
    (lookups : Array Pattern.LookupShape := #[]) :
    Elab.Term.TermElabM Lean.Expr := do
  let some route := Child.Route.propose img dt (cached := cached) (lookups := lookups)
    | throwError "could not locate /cpus or traverse its children in the linked image"
  logInfo m!"proposed /cpus at {route.children.parent}, {route.children.items.length} children"
  return toExpr route

/- The generator groups short segments with the surrounding steps
until the next 1,200-block boundary. It never splits a matched segment.
It may stop early or produce a wrong state. The equality at each cut
and the postcondition at each return are checked in the kernel. -/
section
variable [Runtime.Stack.Window]

private def collectCuts (tree : Option File) (known : Pattern.SkipShape → Bool) (mask : Family.Mask) (d : Data) (start : Cut) (stop : PAddr)
    (shared : Segments.Rule mask d := Segments.bytes mask d) : Elab.Term.TermElabM Lean.Expr := do
  let mut total := 0
  let mut reused := 0
  let mut steps := 0
  let mut pc := start.pc
  let mut state := start.model
  let mut parts := #[]
  let mut candidates : Pattern.SkipShape.Candidates := {}
  -- Bound the generator work. A checked series costs one proposal
  -- iteration and retains its full dynamic block count in the witness.
  for _ in [:proposalBudget d.size] do
    let mut reusedCall := none
    if pc == Pattern.Sweep.startPC then
      if let some dt := tree then
        if (shared.apply pc state).isNone then
          let (updated,hit) := candidates.next dt mask d (Cut.freeze pc state) 1200 known
          candidates := updated
          reusedCall := hit.map fun (n,q) => (n,q.pc,q.model)
    let some (n,dest,t) := reusedCall <|> proposedStep shared pc state | do
      if let some cause := Diagnostic.identify pc state then
        throwError "DTB parser stopped at {pc} in block {total}. {cause.message}"
      throwError "unsupported operation or a load overlapping a protected DTB payload in block {total} at {pc}"
    if n > 1 then reused := reused+n
    steps := steps+n
    total := total+n
    pc := dest
    state := t
    if steps ≥ 1200 || pc == stop then
      let cut := Cut.freeze pc state
      parts := parts.push (steps,cut)
      steps := 0
      state := cut.model
    if pc == stop then
      logInfo m!"proposed {total} blocks in {parts.size} chunks to {pc}, {reused} in multi-block segments"
      if tree.isSome then
        unless candidates.shared.isEmpty do
          logInfo m!"checked separately: {candidates.shared.length} repeated subtree shapes"
        return toExpr (parts.toList,candidates.shared)
      return toExpr parts.toList
  throwError "did not reach {stop} within {proposalBudget d.size} proposal iterations"

def proposeCuts (mask : Family.Mask) (d : Data) (start : Cut) (stop : PAddr)
    (shared : Segments.Rule mask d := Segments.bytes mask d) : Elab.Term.TermElabM Lean.Expr :=
  collectCuts none (fun _ => false) mask d start stop shared

def proposeSkipCuts (dt : File) (known : Pattern.SkipShape → Bool) (mask : Family.Mask) (d : Data) (start : Cut) (stop : PAddr)
    (shared : Segments.Rule mask d) : Elab.Term.TermElabM Lean.Expr :=
  collectCuts (some dt) known mask d start stop shared

end

end M0.Runtime.Reloc
