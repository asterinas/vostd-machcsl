import Verification.M0.Observed
import Verification.M0.Search.Split
import M0.Certificates.Generation.ISA

/-! Check both ISA branches at every CPU slot without requiring the
shared search lengths. The traversal, the three queries and the ISA
loop supply independent evidence to the ordinary family certificate. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.FromFile
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "extension_plan% " src:ident : term => do
  Feature.proposeLoop image (← embedded src)

elab "check_branches " src:ident " as " p:ident ", " h:ident : command => do
  elabCommand (← `(def $p : Feature.Plan := extension_plan% $src))
  elabCommand (← `(theorem $h : Feature.Plan.valid image $src $p := by check_isa_plan))

def fromBranches (dt : File) {na nr ni : Nat} (t : Traversal image dt (harts dt))
    (args : argumentRun dt na) (res : reserveRun dt nr) (rd : initrdRun dt ni)
    (room : (Reserve.off dt).toNat < dt.size)
    (p : Feature.Plan) (isa : p.valid image dt) (stable : p.stable dt = true) :=
  t.certificate args ⟨room,res,rd⟩ (by kernel_rfl) (Feature.Plan.evidence isa stable)

/-- A new child shape can invalidate just one search. Keep every matching
query proof, constructing dynamic cuts only for the searches that miss. -/
def checkSearches (src args reserve initrd : Ident) : CommandElabM Unit := do
  let tree ← liftTermElabM (embedded src)
  if argsFit tree then
    elabCommand (← `(theorem $args : argumentRun $src (Queries.schedule $src .arguments).sum :=
      Queries.args_ok (arguments_ok (by check_arguments $src))))
  else
    elabCommand (← `(check_run $src, arguments as $args))
  if reserveFit tree then
    elabCommand (← `(theorem $reserve : reserveRun $src (Queries.schedule $src .reservations).sum :=
      Queries.trace (w := Stack.Window.deep) (reservations_ok (by check_reservations $src))))
  else
    elabCommand (← `(check_run $src, reservations as $reserve))
  if initrdFit tree then
    elabCommand (← `(theorem $initrd : initrdRun $src (Queries.schedule $src .initramfs).sum :=
      Queries.trace (w := Stack.Window.deep) (initramfs_ok (by check_initrd $src))))
  else
    elabCommand (← `(check_run $src, initramfs as $initrd))

elab "check_dynamic " src:ident " as " result:ident : command => do
  let decl := fun (s : String) => mkIdent (result.getId.appendAfter s)
  let t := decl "Traversal"
  let p := decl "ISA"
  let h := decl "ISA_valid"
  let a := decl "Chosen"
  let b := decl "Tables"
  let c := decl "Initrd"
  elabCommand (← `(check_traversal $src as $t))
  elabCommand (← `(check_branches $src as $p, $h))
  checkSearches src a b c
  elabCommand (← `(def $result := fromBranches $src $t $a $b $c
    (by decide +kernel) $p $h (by kernel_rfl)))

end M0.FileChecks
