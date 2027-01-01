import Lean
import M0.Safety.Launch

/-! Shared dependency checks for machine-code regressions. Each test still
names its own proof obligations and can select a narrower reference. -/
namespace M0.Regression

open Lean Elab Command

def audit (names : List Name) (reference : Name := ``Runtime.fromCertifiedStub) :
    CommandElabM Unit := do
  let allowed ← collectAxioms reference
  for name in names do
    let extra := (← collectAxioms name).filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do
      throwError "{name} added proof dependencies {extra} relative to {reference}"

end M0.Regression
