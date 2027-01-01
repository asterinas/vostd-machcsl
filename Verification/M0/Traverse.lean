import Verification.M0.Direct

/-! A traversal need not share a status-independent loop invariant.
Check the actual enabled set when branch states do not join. The result
can still be reused for changes outside the probe's read set. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.FromFile
open M0.Artifact (image)
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

def fromRuns (dt : File) {na nr ni ne : Nat}
    (t : Traversal image dt (harts dt))
    (args : argumentRun dt na) (res : reserveRun dt nr)
    (rd : initrdRun dt ni) (probe : extensionRun dt ne)
    (room : (Reserve.off dt).toNat < dt.size) :=
  t.certificate args ⟨room,res,rd⟩ (by kernel_rfl) (Family.FeatureProof.ofTrace probe)

private def joinRuns (src a b c d result : Ident) (symbolic : Bool) : CommandElabM Unit := do
  let cert := mkIdent (result.getId.appendAfter "Certificate")
  let t := mkIdent (result.getId.appendAfter "Traversal")
  elabCommand (← `(check_traversal $src as $t))
  Structural.certificate symbolic cert (← `(fromRuns $src $t $a $b $c $d (by decide +kernel))) [t]
  elabCommand (← `(theorem $result : BootFile $src := BootFile.of_searches $cert))

elab "join_runs " src:ident " using " a:ident ", " b:ident ", " c:ident ", " d:ident
    " as " result:ident : command => joinRuns src a b c d result false

elab "trace_boot " src:ident " as " result:ident : command => do
  let decl := fun (suffix : String) => mkIdent (result.getId.appendAfter suffix)
  let a := decl "Chosen"
  let b := decl "Tables"
  let c := decl "Initrd"
  let d := decl "Extensions"
  let symbolic ← checkSearches src a b c
  elabCommand (← `(check_run $src, extensions as $d))
  joinRuns src a b c d result symbolic

end M0.FileChecks
