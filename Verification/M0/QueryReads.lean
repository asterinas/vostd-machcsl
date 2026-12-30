import Verification.M0.Automatic

/-! Infer skippable regions independently for each dynamic boot lookup.
Only the candidate byte ranges come from this pass. The normal checker
proves the entire linked trace under those extra read restrictions. -/
namespace M0.FileChecks.QueryReads
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

private def holes (seen : Array Bool) : List Hole := Id.run do
  let mut parts := #[]
  let mut lo := 40
  for pos in [40:seen.size] do
    if seen[pos]! then
      if lo < pos then parts := parts.push (Hole.mk lo (pos - lo))
      lo := pos+1
  if lo < seen.size then parts := parts.push ⟨lo,seen.size-lo⟩
  return parts.toList

/-- Record every DTB load, including all bytes of a wide read. Proposal
failure only loses the extra cache entry. A missing observation would
cause the guarded execution proof to fail. -/
private def trace [Stack.Window] (d : Data) (start : Cut) (stop : PAddr) :
    Option (List Hole) := do
  let mut seen := Array.replicate d.size false
  let mut pc := start.pc
  let mut state := start.model
  for _ in [:proposalBudget d.size] do
    let block ← program.lookup pc
    let code ← block.sites
    for site in code do
      guard (site.pc == pc)
      if let .load op _ rs imm := site.act then
        if let some (.ptr p) := (state.regs.get rs).add (.lit (imm.signExtend 64)) then
          guard (p.toNat+op.width ≤ seen.size)
          for j in [p.toNat:p.toNat+op.width] do
            seen := seen.set! j true
      let (nextPc,t) ← act d pc (site.row.npc pc) state site.act
      pc := nextPc
      state := t
    if pc == stop then return holes seen
  none

def propose (src : File) : Queries.Search → Option (List Hole)
  | .arguments => @trace Stack.Window.whole (Reloc.Args.data image src)
      (Reloc.Args.start src) M0.Args.returnPC
  | .reservations => @trace Stack.Window.deep (Discover.data image src)
      (Reserve.start src) Geometry.CollectStart.pc
  | .initramfs => @trace Stack.Window.deep (Reserve.initData image src)
      Reserve.initStart Geometry.CollectEnd.pc

open private M0.FileChecks.queryKind from Verification.M0.GuardedQueries

/-- When building a reusable source, extend only the fresh searches.
Previously checked hits, scheduled queries and ISA checks are unchanged. -/
scoped elab_rules : command
  | `(check_run $src:ident, $path:ident as $name:ident) => do
    let some (kind,post) := M0.FileChecks.queryKind path | throwUnsupportedSyntax
    if (← Archive.findQuery src kind).isSome then throwUnsupportedSyntax
    let what := if kind == ``Queries.Search.arguments then Queries.Search.arguments
      else if kind == ``Queries.Search.reservations then .reservations else .initramfs
    let tree ← liftTermElabM (embedded src)
    let some spans := propose tree what | throwUnsupportedSyntax
    let values ← spans.toArray.mapM fun span => do
      let start := Syntax.mkNumLit (toString span.start)
      let len := Syntax.mkNumLit (toString span.size)
      `(Hole.mk $start $len)
    let holes := mkIdent (name.getId.appendAfter "Unread")
    let saved := mkIdent (name.getId.appendAfter "Saved")
    let result := mkCIdent post
    logInfo m!"Checking {path.getId.eraseMacroScopes} with {spans.length} inferred unread intervals"
    elabCommand (← `(def $holes : List Hole := [$values,*]))
    elabCommand (← `(check_guarded_query $src, $path hiding $holes as $saved))
    elabCommand (← `(theorem $name : $result $src (Queries.Saved.blocks $saved) :=
      Queries.Saved.reuse (dt := $src) $saved (by kernel_rfl)))

end M0.FileChecks.QueryReads
