import M0.Runtime.Reloc.Pattern
import M0.Runtime.Reloc.Proposals
import MachCSL.Binary.Embed

/-! A focused kernel check of the compiled CPU enumeration route.
Every CPU and topology child must use a shared instruction proof.
Select the DTB with M0_ARGS_DTB. -/
namespace M0.IteratorChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc M0.Runtime.Reloc.Child

set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

def elf : File := binary_file% ".lake/m0/m0.elf"
def image := elf.load.get (by decide +kernel)

elab "iterator_dtb%" : term => do
  let path := (← IO.getEnv "M0_ARGS_DTB").getD ".lake/m0/virt.dtb"
  MachCSL.Binary.embed path

def dt : File := iterator_dtb%
elab "iterator_route%" : term => proposeRoute image dt
def route : Route := iterator_route%
def harts := (route.children.items.map (fun x => x.kind.delta)).sum

private def accepts (first : Bool) (x : Item) :=
  match x.kind with
  | .cpu _ => Pattern.fits image dt first x.step
  | .topology => Pattern.Topology.fits image dt first x.step

private theorem cons_ok {x : Item} {xs : List Item} {first : Bool}
    (head : accepts first x = true) (tail : Family.walk image dt xs false = true) :
    Family.walk image dt (x :: xs) first = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,tail⟩
  unfold accepts at head
  split at head
  · exact Pattern.child_ok head
  exact Pattern.Topology.child_ok head

theorem children : Family.walk image dt route.children.items true = true := by
  repeat' refine cons_ok (by as_aux_lemma => kernel_rfl) ?_
  kernel_rfl

theorem resources : hartCountOK dt harts = true := by kernel_rfl
theorem metadata : Family.metadata image dt route.children harts = true := by kernel_rfl
theorem search : Family.enter image dt route = true := by
  apply Pattern.Search.fits_ok
  kernel_rfl

theorem enumeration : route.valid image dt harts = true := by
  have a := Family.Agreement.refl (Family.scanMask dt) dt
  obtain ⟨header,data⟩ := Bool.and_eq_true_iff.mp metadata
  exact Bool.and_eq_true_iff.mpr ⟨a.enter_ok search,
    Bool.and_eq_true_iff.mpr ⟨header,a.verify children data⟩⟩

run_cmd do
  let deps := (← Lean.collectAxioms ``enumeration) ++ (← Lean.collectAxioms ``resources)
  let extra := deps.filter fun n => n == ``sorryAx || n.toString.startsWith "M0."
  unless extra.isEmpty do throwError "unexpected client axioms {extra}"
  let cpus := route.children.items.filter fun item =>
    match item.kind with | .cpu _ => true | .topology => false
  let maps := route.children.items.length - cpus.length
  logInfo m!"shared search and calls for CPU nodes {cpus.length}, topology nodes {maps}, enabled harts {harts}"

end M0.IteratorChecks
