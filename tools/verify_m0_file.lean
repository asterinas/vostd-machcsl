import M0.Runtime.Reloc.Family.Choices.Launch
import M0.Runtime.Reloc.Proposals
import MachCSL.Binary.Embed

/-! Check a file-driven boot proof. The term elaborators split large
reductions into local equalities. No cut table is part of the interface. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc
open Family.Queries

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

def elf : File := binary_file% ".lake/m0/m0.elf"
def image := elf.load.get (by decide +kernel)

elab "boot_file%" : term => do
  let path := (← IO.getEnv "M0_ARGS_DTB").getD ".lake/m0/virt.dtb"
  MachCSL.Binary.embed path

def dt : File := boot_file%

private def splitAt [w : Stack.Window] (pick : Cut → Pattern.Sweep.SiteProof w)
    (d : Data) (start : Cut) (s : Search) : Elab.Term.TermElabM Lean.Expr := do
  let sizes := schedule dt s
  if sizes.isEmpty then throwError "unsupported CPU or topology layout"
  let mask := Family.scanMask dt
  let mut ps := #[]
  let mut c := start
  for n in sizes do
    let some t := Pattern.Sweep.advance pick dt mask d c n
      | throwError "cannot execute {n} blocks at {c.pc}"
    ps := ps.push (n,t)
    c := t
  logInfo m!"file schedule from {start.pc} to {c.pc} in {sizes.sum} blocks"
  return toExpr ps.toList

macro "check_search" xs:term "," f:term : tactic =>
  `(tactic| (
    refine Family.Queries.reduce (steps := $xs) (by kernel_rfl) (by kernel_rfl) ?_
    repeat' refine Pattern.Sweep.push (pick := $f) (dt := dt) (by as_aux_lemma => kernel_rfl) ?_
    exact ⟨by kernel_rfl,by decide +kernel⟩))

elab "chosen_steps%" : term =>
  splitAt Pattern.Sweep.shallow (Reloc.Args.data image dt) (Reloc.Args.start dt) .arguments

theorem chosen : arguments image dt = true := by
  unfold arguments
  check_search chosen_steps%, Pattern.Sweep.shallow

section
local instance : Stack.Window := Stack.Window.deep

elab "reserve_steps%" : term =>
  splitAt Pattern.Sweep.deep (Discover.data image dt) (Reserve.start dt) .reservations
elab "initrd_steps%" : term =>
  splitAt Pattern.Sweep.deep (Reserve.initData image dt) Reserve.initStart .initramfs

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
    ?_,by kernel_rfl,by kernel_rfl,?_,by kernel_rfl,by kernel_rfl,
    by kernel_rfl,by decide +kernel,by decide +kernel⟩
  · rw [show Feature.Canonical.offsets dt = file_positions% from by kernel_rfl]
    check_isa_slots
  · rw [show (route dt).children.items = file_children% from by kernel_rfl]
    repeat' refine child (by as_aux_lemma => kernel_rfl) ?_
    rfl

def choices : Family.Selections ready.certificate dt :=
  (ready.selections? (Family.Agreement.refl _ _)).get (by kernel_rfl)

theorem linked : Runtime.FindCode image := by
  iterate 6 constructor
  all_goals decide +kernel

set_option maxHeartbeats 40000000 in
theorem code : Runtime.Linked image :=
  Runtime.Linked.ofChecks linked (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

section
variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

theorem supervisor (fits : deviceFits machine image dt pa fw hid (harts dt) = true) :
    ∃ (s : Selection machine dt pa fw hid) (ap : Nat),
      let n := ap+Metadata.suffixBlocks s.input.config
      s.input.supervisorTo s.index image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap :=
  ready.supervisor code.onBoard fits

theorem reset (fits : stubFits machine image dt fw a (harts dt) = true) :
    ∃ (s : Selection machine dt a.blob fw a.hid.toNat) (ap : Nat),
      let n := ap+Metadata.suffixBlocks s.input.config
      s.input.bootTo s.index a image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap :=
  ready.reset code.onBoard fits

variable (on : Nat → Bool)

theorem supervisorFor
    (fits : deviceFits machine image (choices.layout.file on) pa fw hid (choices.layout.harts on) = true) :
    ∃ (s : Selection machine (choices.layout.file on) pa fw hid) (ap : Nat),
      let n := ap+Metadata.suffixBlocks s.input.config
      s.input.supervisorTo s.index image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap :=
  choices.supervisor on code.onBoard fits

theorem resetFor
    (fits : stubFits machine image (choices.layout.file on) fw a (choices.layout.harts on) = true) :
    ∃ (s : Selection machine (choices.layout.file on) a.blob fw a.hid.toNat) (ap : Nat),
      let n := ap+Metadata.suffixBlocks s.input.config
      s.input.bootTo s.index a image (s.input.formatPoint (GF := GF) s.index image n) ∧
        (∃ count, s.input.Result s.index image n count) ∧ s.input.CopiesFrom s.index image ap :=
  choices.reset on code.onBoard fits

end

run_cmd do
  for (name,basis) in [(``supervisor,``Runtime.fromCertifiedDevice),
                       (``reset,``Runtime.fromCertifiedStub),
                       (``supervisorFor,``Runtime.fromCertifiedDevice),
                       (``resetFor,``Runtime.fromCertifiedStub)] do
    let deps ← Lean.collectAxioms name
    let allowed ← Lean.collectAxioms basis
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"
  logInfo m!"reset and supervisor paths to fmt::write for {harts dt} enabled harts and all valid choices among {choices.layout.isa.plan.rounds.length} slots"

end M0.FileChecks
