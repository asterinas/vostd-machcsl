import M0.Certificates.Family.FromFile
import M0.Certificates.Generation.File
import MachCSL.Tactic.Code
import Verification.M0.Image

/-! Derive the proof for one structural template. Proposals read the
already embedded file and are checked against that same Lean term. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc
open Family.Queries Family.FromFile
open M0.Artifact (image)

private def embedded (src : Syntax) : Elab.Term.TermElabM File := do
  let file ← Elab.Term.elabTermEnsuringType src (some (mkConst ``MachCSL.Binary.File))
  let size ← MachCSL.Tactic.closedNat (mkApp (mkConst ``MachCSL.Binary.File.size) file)
  let mut xs ← MachCSL.Tactic.closedWHNF (mkApp (mkConst ``MachCSL.Binary.File.chunks) file)
  let mut chunks := #[]
  while xs.isAppOf ``List.cons do
    chunks := chunks.push (← MachCSL.Tactic.closedNat xs.getAppArgs[1]!)
    xs ← MachCSL.Tactic.closedWHNF xs.appArg!
  unless xs.isAppOf ``List.nil do throwError "expected an embedded device tree"
  return ⟨size,chunks.toList⟩

elab "chosen_steps% " src:ident : term => do
  let dt ← embedded src
  proposeSearch dt Pattern.Sweep.shallow (Reloc.Args.data image dt) (Reloc.Args.start dt) .arguments

section
local instance : Stack.Window := Stack.Window.deep

elab "reserve_steps% " src:ident : term => do
  let dt ← embedded src
  proposeSearch dt Pattern.Sweep.deep (Discover.data image dt) (Reserve.start dt) .reservations

elab "initrd_steps% " src:ident : term => do
  let dt ← embedded src
  proposeSearch dt Pattern.Sweep.deep (Reserve.initData image dt) Reserve.initStart .initramfs

end

elab "file_positions% " src:ident : term => do
  return toExpr (Feature.Canonical.offsets (← embedded src))

elab "file_children% " src:ident : term => do
  return toExpr (route (← embedded src)).children.items

theorem child {dt : File} {first : Bool} {x : Child.Item} {xs : List Child.Item}
    (check : Pattern.shared image dt first x.step = true)
    (tail : Pattern.covered image dt xs false = true) :
    Pattern.covered image dt (x::xs) first = true :=
  Bool.and_eq_true_iff.mpr ⟨check,tail⟩

macro "check_search " src:ident ", " xs:term ", " f:term : tactic =>
  `(tactic| (
    refine Family.Queries.reduce (steps := $xs) (by kernel_rfl) (by kernel_rfl) ?_
    repeat' refine Pattern.Sweep.push (pick := $f) (dt := $src) (by as_aux_lemma => kernel_rfl) ?_
    exact ⟨by kernel_rfl,by decide +kernel⟩))

/-- Split the three expensive searches into separately checked declarations. -/
elab "derive_boot " src:ident " as " ch:ident ", " tab:ident ", " rd:ident ", " result:ident : command => do
  Elab.Command.elabCommand (← `(theorem $ch : arguments image $src = true := by
    unfold arguments
    check_search $src, chosen_steps% $src, Pattern.Sweep.shallow))
  Elab.Command.elabCommand (← `(theorem $tab : Family.Queries.reservations image $src = true := by
    letI : Stack.Window := Stack.Window.deep
    unfold Family.Queries.reservations
    check_search $src, reserve_steps% $src, Pattern.Sweep.deep))
  Elab.Command.elabCommand (← `(theorem $rd : initramfs image $src = true := by
    letI : Stack.Window := Stack.Window.deep
    unfold initramfs
    check_search $src, initrd_steps% $src, Pattern.Sweep.deep))
  Elab.Command.elabCommand (← `(theorem $result : Ready image $src := by
    refine ⟨$ch,by kernel_rfl,by decide +kernel,$tab,$rd,by kernel_rfl,
      ?_,by kernel_rfl,by kernel_rfl,?_,by kernel_rfl⟩
    · rw [show Feature.Canonical.offsets $src = file_positions% $src from by kernel_rfl]
      check_isa_slots
    · rw [show (route $src).children.items = file_children% $src from by kernel_rfl]
      repeat' refine child (by as_aux_lemma => kernel_rfl) ?_
      rfl))

end M0.FileChecks
