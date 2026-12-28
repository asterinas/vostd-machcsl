import M0.Certificates.Family.Restricted.Rebase
import Verification.M0.Derive

/-! A reusable source profile for heterogeneous CPUs. Check the enabled
and disabled arms of each available slot, including compatible CPUs
that were initially disabled. Check the actual disabled branch of
every slot that must remain off. Ordinary Uniform sources continue
to require both outcomes for every slot. -/

namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family Family.FromFile
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def checkPrefix (p : Feature.Plan) : CommandElabM Term := do
  let mut proof ← `(Restricted.Prefix.suffix (Feature.Loop.done (by decide +kernel)))
  let mut last := true
  for r in p.rounds.reverse do
    let tail := proof
    if r.probe.isEmpty then
      proof ← `(Restricted.Prefix.skip (by kernel_rfl) (by decide +kernel)
        (by decide +kernel) (by check_isa_parts) $tail)
    else if last then
      proof ← `(Restricted.Prefix.suffix (Feature.Loop.last (by check_isa_round)))
    else
      proof ← `(Restricted.Prefix.step (by check_isa_round) $tail)
    last := false
  return proof

/-- Try enabling each inactive slot in turn. The temporary tree only
guides search. All traces, status offsets and choices of branch are
checked on the original file. A failed join confers no permission. -/
private def candidates (src : File) : Except String (Feature.Plan × List Nat) := do
  let mut trial := src
  let mut best ← Feature.proposeRestricted image src
  let mut extra := #[]
  for i in Feature.Canonical.offsets src do
    if !Raw.on src i then
      let sample := Feature.paint trial i true
      if let .ok p := Feature.proposeRestricted image sample then
        extra := extra.push i
        best := p
        trial := sample
  return (best,extra.toList)

elab "restricted_loop% " src:ident " enabling " "[" xs:num,* "]" : term => do
  let original ← embedded src
  let trial := xs.getElems.foldl (fun f i => Feature.paint f i.getNat true) original
  match Feature.proposeRestricted image trial with
  | .error msg => throwError "{msg}"
  | .ok p => return toExpr p

elab "check_restricted_loop " src:ident " as " p:ident ", " h:ident ", " e:ident : command => do
  let tree ← liftTermElabM (embedded src)
  let (plan,extra) ← match candidates tree with
    | .error msg => throwError "{msg}"
    | .ok pair => pure pair
  let proof ← checkPrefix plan
  let xs := extra.toArray.map fun i => Syntax.mkNumLit (toString i)
  elabCommand (← `(def $e : List Nat := [$[$xs],*]))
  elabCommand (← `(def $p : Feature.Plan := restricted_loop% $src enabling [$[$xs],*]))
  elabCommand (← `(theorem $h : Restricted.Valid image $src $p $e :=
    ⟨by check_isa_parts,$proof⟩))

private def checkActiveSource (src file profile : Ident) : CommandElabM Unit := do
  let decl := fun (suffix : String) => mkIdent (profile.getId.appendAfter suffix)
  let p := decl "ISA"
  let e := decl "Extra"
  let h := decl "Valid"
  let t := decl "Traversal"
  let a := decl "Arguments"
  let b := decl "Reservations"
  let d := decl "Initrd"
  let c := decl "Certificate"
  let tree ← liftTermElabM (embedded src)
  elabCommand (← `(check_restricted_loop $src as $p, $h, $e))
  elabCommand (← `(check_traversal $src as $t))
  if argsFit tree && reserveFit tree && initrdFit tree then
    elabCommand (← `(theorem $a : argsFit $src = true := by check_arguments $src))
    elabCommand (← `(theorem $b : reserveFit $src = true := by check_reservations $src))
    elabCommand (← `(theorem $d : initrdFit $src = true := by check_initrd $src))
    elabCommand (← `(def $c := Traversal.certificate $t (Queries.args_ok (arguments_ok $a))
      (Queries.tables_ok (by decide +kernel) (reservations_ok $b) (initramfs_ok $d))
      (by kernel_rfl) (Restricted.Valid.evidence $h (by kernel_rfl))))
  else
    elabCommand (← `(check_run $src, arguments as $a))
    elabCommand (← `(check_run $src, reservations as $b))
    elabCommand (← `(check_run $src, initramfs as $d))
    elabCommand (← `(def $c := Traversal.certificate $t $a ⟨by decide +kernel,$b,$d⟩
      (by kernel_rfl) (Restricted.Valid.evidence $h (by kernel_rfl))))
  elabCommand (← `(theorem $file : BootFile $src := BootFile.of_searches $c))
  elabCommand (← `(theorem $profile : Restricted.Profile image $src $e :=
    Restricted.profile (c := $c)
      ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel⟩ $h))

theorem BootFile.of_restricted {src dt : File} {extra : List Nat}
    (proof : Restricted.Profile image src extra) (ok : Restricted.accepts src dt extra = true) : BootFile dt :=
  proof ok

/-- A reusable parser template may have no active CPU. Neither mode
can actually launch that file, even if a representative can boot. -/
theorem noLaunch_of_empty {dt : File} {r : Resources}
    (read : Runtime.discover dt = some r) (off : r.ids = [])
    (m : MachineConfig) (img : Image) (fw : Nat) :
    (∀ pa hid, ¬ LaunchConditions m img dt pa fw hid) ∧
    (∀ a, ¬ ResetConditions m img dt fw a) := by
  have impossible {pa hid} (s : Runtime.Selection m dt pa fw hid) : False := by
    have eq := Option.some.inj (s.input.decoded.symm.trans read)
    have active : 0 < s.input.resources.ids.length := Nat.zero_lt_of_lt s.index.isLt
    rw [eq,off] at active
    exact Nat.not_lt_zero _ active
  exact ⟨fun _ _ ⟨s,_⟩ => impossible s,fun _ ⟨s,_⟩ => impossible s⟩

/-- An empty template supplies no ISA execution. Find a compatible
representative, check it with the ordinary restricted verifier, then
transfer the permissions back to the template. The `BootFile` conclusion
still requires a positive decoded CPU count before a run can be used. -/
elab "verify_restricted_source " src:ident " as " file:ident ", " profile:ident : command => do
  let tree ← liftTermElabM (embedded src)
  let positions := Feature.Canonical.offsets tree
  if positions.any (Raw.on tree) then
    checkActiveSource src file profile
    return
  let some pos := positions.find? (fun i =>
    (Feature.proposeRestricted image (Feature.paint tree i true)).isOk)
    | throwError "No CPU slot supplied a usable ISA representative"
  let decl := fun (suffix : String) => mkIdent (profile.getId.appendAfter suffix)
  let base := decl "Representative"
  let proof := decl "Active"
  let prior := decl "ActiveExtra"
  let covered := decl "Covered"
  let extra := decl "Extra"
  let index := Syntax.mkNumLit (toString pos)
  elabCommand (← `(def $base : File := sample_active% $src, $index))
  checkActiveSource base (decl "ActiveFile") proof
  elabCommand (← `(theorem $covered : Restricted.accepts $base $src $prior = true := by kernel_rfl))
  elabCommand (← `(def $extra := Restricted.restored $base $src $prior))
  elabCommand (← `(theorem $profile : Restricted.Profile image $src $extra :=
    Restricted.Profile.rebase $proof $covered (masks_eq (by kernel_rfl))
      (beq_iff_eq.mp (by kernel_rfl))))
  elabCommand (← `(theorem $file : BootFile $src := BootFile.of_restricted $proof $covered))

end M0.FileChecks
