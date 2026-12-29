import M0.Certificates.Checks.Discovery
import M0.Certificates.Checks.Sweep
import M0.Certificates.Generation.Proposals
import Verification.M0.Image
import Verification.M0.DeviceTree

/-! Strict coverage check for the searches in Verification.M0.Trace.
The generator finds the actual loop boundaries in the linked execution.
The kernel checks every proposed series without an interpreter fallback.
The enclosing paths are certified separately by Verification.M0.Trace. -/
namespace M0.SearchChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Pattern.Sweep

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

open M0.Artifact (image)

def dt : File := required_tree%

theorem memory : Family.discover image dt Pattern.Discovery.count = true :=
  Pattern.Discovery.fits_ok (by kernel_rfl)

abbrev Case := Cut × Nat × Cut

private def sample [w : Stack.Window] (pick : Cut → SiteProof w)
    (d : Data) (start : Cut) (stop : PAddr) (passes : Nat) : Elab.Term.TermElabM Lean.Expr := do
  let some tree := Fdt.parse dt | throwError "invalid device tree"
  let slots := (tree.children.filter (·.named "cpu")).length
  let mask := Family.scanMask dt
  let compare := (← IO.getEnv "M0_REPLAY_SHARED") == some "1"
  let mut pc := start.pc
  let mut s := start.model
  let mut cpus := 0
  let mut cores := 0
  let mut total := 0
  let mut tests : Array Case := #[]
  for _ in [:200000] do
    if pc == stop then break
    match propose pick dt mask d pc s with
    | some (n,t) =>
      let c := Cut.freeze pc s
      -- Width can vary within one series. Replay its certified pieces
      -- and the four connecting blocks to count each kind of node.
      let mut atCut := c
      let mut remaining := n
      for _ in [:batchSize] do
        let some (k,_) := suggest dt atCut | throwError "missing parameters"
        let some (used,out) := applyAt pick dt mask d atCut | throwError "missing sweep"
        if k == .cpu then cpus := cpus+1 else cores := cores+1
        if used == remaining then
          unless Pattern.ISA.same out t do throwError "inconsistent sweep result"
          remaining := 0
          break
        unless used+4 < remaining do throwError "invalid sweep length"
        let some linked := Family.advance mask d out 4 | throwError "missing sweep link"
        atCut := linked
        remaining := remaining - used - 4
      unless remaining == 0 do throwError "incomplete sweep"
      if compare then
        let some raw := Family.advance mask d c n | throwError "raw execution failed"
        unless Pattern.ISA.same raw t do throwError "raw execution disagreed at {pc}"
      tests := tests.push (c,n,t)
      total := total+n
      pc := t.pc
      s := t.model
    | none =>
      let some (q,v) := Family.step mask d pc s | throwError "unsupported instruction at {pc}"
      pc := q
      s := v
  unless pc == stop && slots > 0 && cpus == passes*slots && cores == passes*slots do
    throwError "expected {passes} passes over {slots} slots, found {cpus} CPU and {cores} core visits"
  logInfo m!"shared {cpus} CPU and {cores} core visits in {tests.size} segments ({total} blocks)"
  return toExpr tests.toList

def Verified [Stack.Window] (d : Data) (xs : List Case) : Prop :=
  ∀ x ∈ xs, Family.advance (Family.scanMask dt) d x.1 x.2.1 = some x.2.2

theorem cons [w : Stack.Window] (pick : Cut → SiteProof w)
    {d : Data} {x : Case} {xs : List Case}
    (hit : series pick dt (Family.scanMask dt) d batchSize x.1 = some x.2)
    (rest : Verified d xs) : Verified d (x::xs) := by
  intro y h
  rcases List.mem_cons.mp h with rfl|tail
  · exact series_ok hit
  exact rest y tail

section
local instance : Stack.Window := .whole

elab "chosen_cases%" : term =>
  sample argumentSites (Reloc.Args.data image dt) (Reloc.Args.start dt) M0.Args.returnPC 2

theorem chosen : Verified (Reloc.Args.data image dt) chosen_cases% := by
  repeat' refine cons argumentSites (by as_aux_lemma => kernel_rfl) ?_
  simp [Verified]

end

section
local instance : Stack.Window := Stack.Window.deep

elab "reserved_cases%" : term =>
  sample deep (Discover.data image dt) (Reserve.start dt) Geometry.CollectStart.pc 2

elab "initrd_cases%" : term =>
  sample deep (Reserve.initData image dt) Reserve.initStart Geometry.CollectEnd.pc 1

theorem reservations : Verified (Discover.data image dt) reserved_cases% := by
  repeat' refine cons deep (by as_aux_lemma => kernel_rfl) ?_
  simp [Verified]

theorem initramfs : Verified (Reserve.initData image dt) initrd_cases% := by
  repeat' refine cons deep (by as_aux_lemma => kernel_rfl) ?_
  simp [Verified]

end
end M0.SearchChecks
