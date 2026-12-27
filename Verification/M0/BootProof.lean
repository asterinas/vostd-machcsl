import M0.Certificates.Family.FromFile
import M0.Certificates.Generation.File
import Verification.M0.Search.Split
import Verification.M0.Layout

/-! Derive the proof for one structural template. Proposals read the
already embedded file and are checked against that same Lean term. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc
open Family.Queries Family.FromFile
open M0.Artifact (image)

elab "file_positions% " src:ident : term => do
  return toExpr (Feature.Canonical.offsets (← embedded src))

elab "file_children% " src:ident : term => do
  return toExpr (route (← embedded src)).children.items

theorem child {dt : File} {first : Bool} {x : Child.Item} {xs : List Child.Item}
    (check : Pattern.shared image dt first x.step = true)
    (tail : Pattern.covered image dt xs false = true) :
    Pattern.covered image dt (x::xs) first = true :=
  Bool.and_eq_true_iff.mpr ⟨check,tail⟩

/-- Split the three expensive searches into separately checked declarations. -/
elab "derive_boot " src:ident " as " ch:ident ", " tab:ident ", " rd:ident ", " result:ident : command => do
  let a := mkIdent (ch.getId.appendAfter "_checked")
  let r := mkIdent (tab.getId.appendAfter "_checked")
  let i := mkIdent (rd.getId.appendAfter "_checked")
  let fits := mkIdent (result.getId.appendAfter "Layout")
  Elab.Command.elabCommand (← `(theorem $a : argsFit $src = true := by check_arguments $src))
  Elab.Command.elabCommand (← `(theorem $r : reserveFit $src = true := by check_reservations $src))
  Elab.Command.elabCommand (← `(theorem $i : initrdFit $src = true := by check_initrd $src))
  Elab.Command.elabCommand (← `(theorem $fits : LayoutFits $src := by
    refine ⟨$a,by kernel_rfl,by decide +kernel,$r,$i,?_,by kernel_rfl,by kernel_rfl,?_,by kernel_rfl⟩
    · rw [show Feature.Canonical.offsets $src = file_positions% $src from by kernel_rfl]
      check_isa_slots
    · rw [show (route $src).children.items = file_children% $src from by kernel_rfl]
      repeat' refine child (by as_aux_lemma => kernel_rfl) ?_
      rfl))
  Elab.Command.elabCommand (← `(theorem $result : Ready image $src := LayoutFits.ready $fits))
  Elab.Command.elabCommand (← `(theorem $ch : arguments image $src = true := arguments_ok $a))
  Elab.Command.elabCommand (← `(theorem $tab : Family.Queries.reservations image $src = true :=
    reservations_ok $r))
  Elab.Command.elabCommand (← `(theorem $rd : initramfs image $src = true := initramfs_ok $i))

end M0.FileChecks
