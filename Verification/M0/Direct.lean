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
  t.certificate (Queries.args_ok args) (Queries.tables_ok room tables initrd)
    (by kernel_rfl) (Feature.Plan.evidence isa stable)

theorem BootFile.of_searches {dt : File} {masks : Feature.Masks}
    (c : Family.Certificate image dt (harts dt) masks) :
    BootFile dt := by
  intro r read _
  rw [← FromFile.harts_eq read]
  exact ⟨c.forSource⟩

/-- Split long symbolic searches at the file-derived schedule. The last
theorem has no obligations about parser execution or CPU positions. -/
elab "replay_boot " src:ident " as " result:ident : command => do
  let decl := fun (suffix : String) => mkIdent (result.getId.appendAfter suffix)
  let p := decl "ISA"
  let h := decl "ISA_valid"
  let t := decl "Traversal"
  let ch := decl "Chosen"
  let tab := decl "Tables"
  let rd := decl "Initrd"
  let cert := decl "Certificate"
  elabCommand (← `(check_query $src, arguments as $ch))
  elabCommand (← `(check_query $src, reservations as $tab))
  elabCommand (← `(check_query $src, initramfs as $rd))
  elabCommand (← `(check_traversal $src as $t))
  elabCommand (← `(check_branches $src as $p, $h))
  elabCommand (← `(def $cert := fromSearches $src $p $t $ch $tab $rd
    (by decide +kernel) $h (by kernel_rfl)))
  elabCommand (← `(theorem $result : BootFile $src := BootFile.of_searches $cert))

end M0.FileChecks
