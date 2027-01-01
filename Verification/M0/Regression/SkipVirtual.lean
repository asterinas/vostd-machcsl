import Verification.M0.Search.Virtual
import Verification.M0.Regression.Bytes

/-! Reuse the one-hart comparison proofs across a different CPU count
and a changed CPU subtree. These checks can never generate execution cuts. -/
namespace M0.VirtualQueries
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

def covered (dt : File) :=
  (Runtime.discover dt).isSome && arguments.accepts dt && tables.accepts dt &&
    initrd.accepts dt && memory.accepts dt && processors.accepts dt && extensions.accepts dt

/-- The same precondition gives all eight compiled lookups, including the
alias retry, with independent execution lengths and real caller ABIs. -/
theorem queries {dt : File} (ok : covered dt = true) :
    (∃ n, argumentRun dt n) ∧ (∃ n, reserveRun dt n) ∧ (∃ n, initrdRun dt n) ∧
    (∃ n, Family.discover M0.Artifact.image dt n = true) ∧
    (∃ n, ∀ xs, Family.enter M0.Artifact.image dt
      ⟨n,⟨Queries.parent dt,Queries.firstChild dt,xs⟩⟩ = true) ∧
    (∃ n, Queries.FindNext.Cpus.ISA.Prefix M0.Artifact.image dt (extensions.target dt) n) := by
  simp only [covered,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hit,a⟩,r⟩,i⟩,m⟩,p⟩,e⟩ := ok
  exact ⟨arguments.trace hit a,tables.trace hit r,initrd.trace hit i,memory.trace hit m,
    processors.trace hit p,extensions.trace hit e⟩

/-- Grow only the reg fields of the processors to two cells per hart. -/
elab "wide_cpus%" : term => do
  let some dt := Regression.twoCellIds dt8 | throwError "Cannot widen CPU identifiers"
  return Regression.fileExpr dt

def wide : File := wide_cpus%

theorem qemu : covered dt1 = true ∧ covered dt8 = true ∧ covered wide = true :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

example : wide.size = dt8.size+32 ∧ Runtime.discover wide = Runtime.discover dt8 :=
  ⟨by kernel_rfl,by kernel_rfl⟩

-- Exercise the same dispatcher used when the complete traversal is new.
check_traversal dt1 as entered

run_cmd do
  let some proof := (← getConstInfo ``enteredEnterExists).value? (allowOpaque := true)
    | throwError "No structural /cpus entry proof"
  unless proof.getUsedConstants.contains ``Structural.Processor.trace &&
      proof.getUsedConstants.contains ``processors do
    throwError "Expected the checked processor search library"
  if (← getEnv).contains `M0.VirtualQueries.enteredEnterCuts then
    throwError "Unexpected /cpus entry replay"
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``queries, ``qemu, ``entered] do
    unless ← Archive.permitted allowed name do throwError "{name} added proof dependencies"

end M0.VirtualQueries
