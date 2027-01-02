import Verification.M0.AdaptiveISA

/-! Combine a fresh or supplied traversal with the same root searches.
Only the ISA evidence varies between a selected path and a branch proof. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.FromFile
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

theorem BootFile.of_searches {dt : File} {masks : Feature.Masks}
    (c : Family.Certificate image dt (harts dt) masks) :
    BootFile dt := by
  intro r read _
  rw [← FromFile.harts_eq read]
  exact ⟨c.forSource⟩

def certifyQueries (src root t cert : Ident) (isa : Term) (chosen : Bool := false) :
    CommandElabM Unit := do
  let a := Structural.suffix root "Arguments"
  let b := Structural.suffix root "Reservations"
  let d := Structural.suffix root "Initrd"
  AdaptiveISA.prepareQueries src root
  let symbolic ← checkSearches src a b d
  Structural.certificate (symbolic || chosen) cert (← `(Traversal.certificate $t $a ⟨by decide +kernel,$b,$d⟩
    (by kernel_rfl) $isa)) [t]

def certifyTraversal (src file root : Ident) (isa : Term)
    (chosen : Bool := false) : CommandElabM Unit := do
  let t := Structural.suffix root "Traversal"
  let c := Structural.suffix root "Certificate"
  AdaptiveISA.prepareTraversal src root
  elabCommand (← `(check_traversal $src as $t))
  certifyQueries src root t c isa chosen
  elabCommand (← `(theorem $file : BootFile $src := BootFile.of_searches $c))

/-- Check both status choices before transferring this layout to new selections. -/
def branchBoot (src file : Ident) : CommandElabM Unit := do
  let p := Structural.suffix file "ISA"
  let h := Structural.suffix file "ISA_valid"
  elabCommand (← `(check_branches $src as $p, $h))
  certifyTraversal src file file (← `(Feature.Plan.evidence $h (by kernel_rfl)))

end M0.FileChecks
