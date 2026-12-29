import Verification.M0.Mixed

/-! Choose a method of proving the parser obligations from the input
file. The same dispatcher checks a standalone target and builds a
reusable source profile. All proposals are checked in Lean. -/
namespace M0.FileChecks
open Lean Elab Command MachCSL M0.Runtime M0.Runtime.Reloc Family
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private inductive Method where
  | shared
  | replay
  | dynamic
  | observed

private def methodFor (tree : File) : Method := Id.run do
  let branches := (Feature.Canonical.accepts image tree (Feature.Canonical.offsets tree) &&
    (Feature.Canonical.layout tree).stable tree) ||
    (Feature.proposePlan image tree).toOption.any (·.stable tree)
  if !branches then return .observed
  let r := FromFile.route tree
  if Pattern.covered image tree r.children.items true && Pattern.Discovery.fits image tree &&
      Pattern.Search.fits image tree r.children.parent r.children.start r.lookupBlocks &&
      argsFit tree && reserveFit tree && initrdFit tree then return .shared
  if Queries.arguments image tree && Queries.reservations image tree &&
      Queries.initramfs image tree then return .replay
  return .dynamic

private def follow (x : Ident) (tag : String) := mkIdent (x.getId.appendAfter tag)

private def loopProfile (src u cert root : Ident) : CommandElabM Unit := do
  let p := follow root "ISA"
  let valid := follow root "ISA_valid"
  elabCommand (← `(theorem $u : Uniform image $src :=
    .loop (c := $cert) (p := ⟨$p,$valid⟩)
      ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel⟩ (by kernel_rfl)))

private def singleProfile (src u cert : Ident) : CommandElabM Unit := do
  let cache := follow u "Fixed"
  elabCommand (← `(theorem $cache : FixedStatuses $cert :=
    ⟨⟨by kernel_rfl,by kernel_rfl,Feature.Canonical.positions_rounds $src _,
      by kernel_rfl,by decide +kernel⟩,by decide +kernel⟩))
  elabCommand (← `(theorem $u : Uniform image $src :=
    .single (c := $cert) (i := (Feature.Canonical.offsets $src).headD 0)
      $cache (by kernel_rfl) (by kernel_rfl)))

private def checkActive (src file : Ident) (profile : Option Ident) : CommandElabM Unit := do
  let tree ← liftTermElabM (embedded src)
  let cert := follow file "Certificate"
  let positions := Feature.Canonical.offsets tree
  -- With one slot every launch takes the same active branch. Its actual
  -- ISA mask is enough for the reusable profile, even on a pattern miss.
  if (profile.isNone || positions.length == 1) &&
      !Feature.Canonical.accepts image tree positions then
    selectedBoot src file
    if let some u := profile then singleProfile src u cert
    return
  match methodFor tree with
  | .shared =>
    let ready := follow file "Ready"
    elabCommand (← `(inspect_boot $src as $ready))
    elabCommand (← `(theorem $file : BootFile $src := BootFile.of_ready $ready))
    if let some u := profile then
      elabCommand (← `(theorem $u : Uniform image $src :=
        .of_ready $ready (by kernel_rfl) (by kernel_rfl) (by kernel_rfl) (by decide +kernel)))
  | .replay =>
    logInfo "Replaying file-specific searches and CPU walk"
    elabCommand (← `(replay_boot $src as $file))
    if let some u := profile then loopProfile src u cert file
  | .dynamic =>
    logInfo "Checking file-specific traversal lengths and both status branches"
    elabCommand (← `(check_dynamic $src as $cert))
    elabCommand (← `(theorem $file : BootFile $src := BootFile.of_searches $cert))
    if let some u := profile then loopProfile src u cert cert
  | .observed =>
    if profile.isSome && positions.length != 1 then
      throwError "The ISA branches did not join. A reusable source needs a proof for every nonempty selection. The selected path can be checked with M0_TARGET_DTB."
    logInfo "Checking the actual status branches and query lengths"
    elabCommand (← `(trace_boot $src as $file))
    if let some u := profile then singleProfile src u cert

elab "sample_active% " src:ident ", " pos:num ", " len:num : term => do
  let some width := StatusWidth.ofLength len.getNat
    | throwError "The CPU status field does not have an editable width"
  let dt := Feature.paint (← embedded src) pos.getNat true width
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr dt.size) (toExpr dt.chunks)

-- Compare the offsets as ordinary data. Reducing definitional equality
-- between the two full parser runs can exhaust the kernel's memory.
private def holePairs (m : Mask) :=
  (m.ram :: m.fields).map (fun h => (h.start,h.size))

private theorem holePairs_ok (m : Mask) :
    (holePairs m).map (fun p => Hole.mk p.1 p.2) = m.ram :: m.fields := by
  simp [holePairs,List.map_map,Function.comp_def]

theorem masks_eq {a b : Mask} (ok : (holePairs a == holePairs b) = true) :
    a = b := by
  have eq := holePairs_ok a
  rw [beq_iff_eq.mp ok,holePairs_ok] at eq
  obtain ⟨x,y⟩ := List.cons.inj eq.symm
  exact congr (congrArg Mask.mk x) y

/-- A disabled source cannot itself witness a nonempty ISA scan. Try a
representative with the first slot enabled. The rebase proof checks the
original input again, including its masks and every immutable byte. -/
def deriveFile (src file : Ident) (profile : Option Ident := none) : CommandElabM Unit := do
  let tree ← liftTermElabM (embedded src)
  let positions := Feature.Canonical.offsets tree
  -- A missing status is enabled by the kernel. Longer values such as
  -- "disabled" and the short "ok" also fall outside the five-byte editor.
  -- Use the actual child classifications, without inventing a status slot.
  -- When count_processors skips an otherwise usable CPU there is no
  -- one-to-one mapping from editable status slots to counted harts.
  if positions.isEmpty || (positions.any fun i => !Raw.encoded tree i) ||
      (profile.isNone && !Raw.inventory tree) then
    if profile.isSome then
      throwError "A mutable five-byte status profile needs an explicit okay/fail field on each CPU. Use verify_input for this layout."
    let some parsed := Fdt.parse tree | throwError "Invalid DTB"
    unless parsed.children.any (fun n => (Fdt.hartId tree n).isSome) do
      throwError "No enabled CPU in the selected DTB"
    logInfo "Checking the actual CPU status encodings and ISA probe"
    selectedBoot src file
    return
  if positions.any (Raw.on tree) then
    checkActive src file profile
    return
  let i :: _ := positions | throwError "No CPU status slots in this device tree"
  let base := follow file "Representative"
  let active := follow file "Active"
  let evidence := follow file "Layout"
  logInfo "No active CPU. Checking one enabled representative and transferring its layout."
  let idx := Syntax.mkNumLit (toString i)
  elabCommand (← `(def $base : File := sample_active% $src, $idx, 5))
  checkActive base active (some evidence)
  elabCommand (← `(theorem $file : BootFile $src :=
    BootFile.of_profile $evidence (by kernel_rfl)))
  if let some u := profile then
    elabCommand (← `(theorem $u : Uniform image $src :=
      Uniform.rebase $evidence (by kernel_rfl) (masks_eq (by kernel_rfl)) (masks_eq (by kernel_rfl))
        (by kernel_rfl) (by kernel_rfl) (by decide +kernel)))

elab "verify_source " src:ident " as " file:ident ", " u:ident : command =>
  deriveFile src file (some u)

end M0.FileChecks
