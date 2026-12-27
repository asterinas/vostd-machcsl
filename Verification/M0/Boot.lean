import M0.Certificates.Family.FromFile
import M0.Certificates.Generation.File
import Verification.M0.Image
import Verification.M0.DeviceTree

/-! Check a file-driven boot proof. The term elaborators split large
reductions into local equalities. No cut table is part of the interface. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc
open Family.Queries

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

open M0.Artifact (image code)
def dt : File := required_tree%

macro "check_search" xs:term "," f:term : tactic =>
  `(tactic| (
    refine Family.Queries.reduce (steps := $xs) (by kernel_rfl) (by kernel_rfl) ?_
    repeat' refine Pattern.Sweep.push (pick := $f) (dt := dt) (by as_aux_lemma => kernel_rfl) ?_
    exact ⟨by kernel_rfl,by decide +kernel⟩))

elab "chosen_steps%" : term =>
  proposeSearch dt Pattern.Sweep.shallow (Reloc.Args.data image dt) (Reloc.Args.start dt) .arguments

theorem chosen : arguments image dt = true := by
  unfold arguments
  check_search chosen_steps%, Pattern.Sweep.shallow

section
local instance : Stack.Window := Stack.Window.deep

elab "reserve_steps%" : term =>
  proposeSearch dt Pattern.Sweep.deep (Discover.data image dt) (Reserve.start dt) .reservations
elab "initrd_steps%" : term =>
  proposeSearch dt Pattern.Sweep.deep (Reserve.initData image dt) Reserve.initStart .initramfs

theorem tables : reservations image dt = true := by
  unfold reservations
  check_search reserve_steps%, Pattern.Sweep.deep

theorem initrd : initramfs image dt = true := by
  unfold initramfs
  check_search initrd_steps%, Pattern.Sweep.deep

end

open Family.FromFile

elab "file_positions%" : term => return toExpr (Feature.Canonical.offsets dt)
elab "file_children%" : term => return toExpr (route dt).children.items

private theorem child {first : Bool} {x : Child.Item} {xs : List Child.Item}
    (check : Pattern.shared image dt first x.step = true)
    (tail : Pattern.covered image dt xs false = true) :
    Pattern.covered image dt (x::xs) first = true :=
  Bool.and_eq_true_iff.mpr ⟨check,tail⟩

theorem ready : Ready image dt := by
  refine ⟨chosen,by kernel_rfl,by decide +kernel,tables,initrd,by kernel_rfl,
    ?_,by kernel_rfl,by kernel_rfl,?_,by kernel_rfl⟩
  · rw [show Feature.Canonical.offsets dt = file_positions% from by kernel_rfl]
    check_isa_slots
  · rw [show (route dt).children.items = file_children% from by kernel_rfl]
    repeat' refine child (by as_aux_lemma => kernel_rfl) ?_
    rfl

section
variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

theorem supervisor (fits : deviceFits machine image dt pa fw hid (harts dt) = true) :
    SupervisorSafety (GF := GF) image dt pa fw hid :=
  ready.supervisor code.onBoard fits

theorem reset (fits : stubFits machine image dt fw a (harts dt) = true) :
    ResetSafety (GF := GF) image dt fw a :=
  ready.reset code.onBoard fits

end

end M0.FileChecks
