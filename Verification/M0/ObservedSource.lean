import Verification.M0.QueryReads
import MachCSL.Binary.Embed

/-! The optional source is a Lake input separate from the requested target.
Checking additional targets with the same source reuses this module.
Export each dynamic query independently, even when the next target
cannot reuse the entire CPU profile. -/
namespace M0.ObservedSource
open Lean Elab Command M0.FileChecks

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "check_observed_source" : command => do
  let some path ← IO.getEnv "M0_OBSERVED_DTB" | return
  let literal := Syntax.mkStrLit path
  let src := mkIdent `tree
  let file := mkIdent `file
  let profile := mkIdent `profile
  elabCommand (← `(def $src : M0.File := binary_file% $literal))
  elabCommand (← `(verify_observed_source $src as $file, $profile))

open scoped M0.FileChecks.QueryReads in
check_observed_source

end M0.ObservedSource
