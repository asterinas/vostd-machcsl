import Verification.M0.Replay

/-! Recover a file certificate when a CPU subtree has different bytes
or length from the shared search pattern. Use the same interpreter,
query postconditions and processor enumeration as the fast path. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.FromFile
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

def fromSearches (dt : File) (p : Feature.Plan)
    (t : Traversal image dt (harts dt))
    (args : Queries.arguments image dt = true)
    (tables : Queries.reservations image dt = true)
    (initrd : Queries.initramfs image dt = true)
    (room : (Reserve.off dt).toNat < dt.size)
    (isa : p.valid image dt) (stable : p.stable dt = true) :=
  fromBranches dt t (Queries.args_ok args)
    (Queries.trace (w := Stack.Window.deep) tables) (Queries.trace (w := Stack.Window.deep) initrd)
    room p isa stable

theorem BootFile.of_searches {dt : File} {masks : Feature.Masks}
    (c : Family.Certificate image dt (harts dt) masks) :
    BootFile dt := by
  intro r read _
  rw [← FromFile.harts_eq read]
  exact ⟨c.forSource⟩

/-- Try the old block schedule only for calls whose reusable proofs
failed. The caller falls back to dynamically measured cuts on a miss. -/
private def scheduled (src : Ident) (tree : File) (kind : Queries.Search) (result : Ident) :
    CommandElabM Bool := do
  let proof := mkIdent (result.getId.appendAfter "Scheduled")
  match kind with
  | .arguments =>
    unless Queries.arguments image tree do return false
    elabCommand (← `(check_query $src, arguments as $proof))
    elabCommand (← `(theorem $result : argumentRun $src (Queries.schedule $src .arguments).sum :=
      Queries.args_ok $proof))
  | .reservations =>
    unless Queries.reservations image tree do return false
    elabCommand (← `(check_query $src, reservations as $proof))
    elabCommand (← `(theorem $result : reserveRun $src (Queries.schedule $src .reservations).sum :=
      Queries.trace (w := Stack.Window.deep) $proof))
  | .initramfs =>
    unless Queries.initramfs image tree do return false
    elabCommand (← `(check_query $src, initramfs as $proof))
    elabCommand (← `(theorem $result : initrdRun $src (Queries.schedule $src .initramfs).sum :=
      Queries.trace (w := Stack.Window.deep) $proof))
  return true

elab "replay_boot " src:ident " as " result:ident : command => do
  let cert := mkIdent (result.getId.appendAfter "Certificate")
  checkDynamic src result cert (scheduled src)
  elabCommand (← `(theorem $result : BootFile $src := BootFile.of_searches $cert))

end M0.FileChecks
