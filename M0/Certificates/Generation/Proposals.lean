import M0.DeviceTree.CPU.Boot
import M0.DeviceTree.Arguments.Diagnostic
import M0.Certificates.Checks
import M0.Certificates.Checks.Search
import M0.Certificates.Generation.File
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

namespace Child.Route

open Allocation Allocation.Processors Node.Cpus

/-- This bounded search is only used to propose witnesses. The proof
checks the exact run without assuming that this search succeeds. -/
private def untilReturn (d : Data) (entry stop : PAddr) (initial : Model)
    (budget : Nat) : Option (Nat × Model) := do
  let mut pc := entry
  let mut s := initial
  for j in [:budget] do
    let (nextPC,t) ← Reloc.step program d pc s
    if nextPC == stop then return (j+1,t)
    pc := nextPC
    s := t
  none

private def cursor (dt : File) (t : Model) (slot : Nat) : Option Nat := do
  let some (.ptr k) := Reloc.lookup slot 8 t.cells | none
  guard (Fdt.word dt 8 ≤ k.toNat)
  return k.toNat - Fdt.word dt 8

def propose (img : Image) (dt : File) (budget := proposalBudget dt.size) : Option Route := do
  let tree ← Fdt.parse dt
  let ro := roBytes img
  let p := Family.Queries.parent dt
  let first := Family.Queries.firstChild dt
  let (blocks,parent,start) ←
    if Pattern.Search.count ≤ budget && Pattern.Search.fits img dt p first Pattern.Search.count then
      some (Pattern.Search.count,p,first)
    else do
      let (n,t) ← untilReturn (Enter.data dt ro) KA.cpus Buffer.startPC Enter.initial budget
      pure (n,← cursor dt t 0x3d88,← cursor dt t 0x3d60)
  let mut pos := start
  let mut children := #[]
  for node in tree.children do
    let kind := if node.named "cpu" then Kind.cpu (Fdt.hartId dt node).isSome else Kind.topology
    let f := counting children.isEmpty
    let step : Step := ⟨parent,pos,0,node.name.length,0⟩
    let candidate := match kind with
      | .topology => Pattern.Topology.candidate dt step
      | .cpu _ =>
        let n := ((Pattern.Form.ofLength step.length).map Pattern.Form.blocks).getD 0
        {step with stop := Family.Queries.nextChild dt pos, blocks := n}
    let (n,stop) ← if candidate.blocks ≤ budget && Pattern.shared img dt children.isEmpty candidate then
        some (candidate.blocks,candidate.stop)
      else do
        let (n,u) ← untilReturn (raw dt ro (writable f)) KA.fdtChild f.ret
          (Child.start f step dt) budget
        pure (n,← cursor dt u f.cursor)
    guard (pos < stop)
    children := children.push (Item.mk {step with stop,blocks := n} kind)
    pos := stop
  return ⟨blocks,⟨parent,start,children.toList⟩⟩

end Child.Route

open Lean

def proposeRoute (img : Image) (dt : File) : Elab.Term.TermElabM Lean.Expr := do
  let some route := Child.Route.propose img dt
    | throwError "could not locate /cpus or traverse its children in the linked image"
  logInfo m!"proposed /cpus at {route.children.parent}, {route.children.items.length} children"
  return toExpr route

/- The generator proposes a complete symbolic state every 1,200 blocks
or at the boundaries of a shared segment.
It may stop early or produce a wrong state. The equality at each cut
and the postcondition at each return are checked in the kernel. -/
section
variable [Runtime.Stack.Window]

def proposeCuts (mask : Family.Mask) (d : Data) (start : Cut) (stop : PAddr)
    (shared : PAddr → Model → Option (Nat × Cut) := fun _ _ => none) : Elab.Term.TermElabM Lean.Expr := do
  let mut total := 0
  let mut reused := 0
  let mut steps := 0
  let mut pc := start.pc
  let mut state := start.model
  let mut parts := #[]
  -- Bound the generator work. A checked series costs one proposal
  -- iteration and retains its full dynamic block count in the witness.
  for _ in [:proposalBudget d.size] do
    match shared pc state with
    | some (n,t) =>
      if n == 0 then throwError "empty shared segment at {pc}"
      if steps > 0 then parts := parts.push (steps, Cut.freeze pc state)
      parts := parts.push (n,t)
      reused := reused+n
      total := total+n
      steps := 0
      state := t.model
      pc := t.pc
    | none =>
      let some (dest,t) := Family.step mask d pc state | do
        if let some cause := Diagnostic.identify pc state then
          throwError "DTB parser stopped at {pc} in block {total}. {cause.message}"
        throwError "unsupported operation or a load overlapping a protected DTB payload in block {total} at {pc}"
      state := t
      pc := dest
      steps := steps+1
      total := total+1
      if steps == 1200 || pc == stop then
        parts := parts.push (steps, Cut.freeze pc state)
        steps := 0
    if pc == stop then
      logInfo m!"proposed {total} blocks in {parts.size} chunks to {pc}, {reused} in shared segments"
      return toExpr parts.toList
  throwError "did not reach {stop} within {proposalBudget d.size} proposal iterations"

end

end M0.Runtime.Reloc
