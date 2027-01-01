import M0.DeviceTree.Format.Stopped
import Verification.M0.Regression.SkipCpusEntry

/-! One static caller frame serves a direct root gap, a shifted gap
and a longer NOP run. All sibling and terminal offsets come from the
checked document and all programs use the same ELF. -/
namespace M0.TreeEndpoint
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries Fdt.Format
open M0.Artifact (image)
open M0.RelocatedSuffix (long)
open M0.SkipComparison (site opening library)
open M0.Regression (rawBytes fileExpr word)

local instance endWindow : Stack.Window := .whole
set_option maxHeartbeats 64000000
set_option maxRecDepth 65536

theorem siteOK : Library.Site site image := by
  refine ⟨by decide,by decide,by decide,by decide,?_⟩
  intro dt
  exact SkipCpusEntry.fits.ro

theorem saved : Library.Saved opening site image := by
  refine ⟨siteOK,SkipComparison.checked,?_,?_⟩
  · decide +kernel
  intro dt
  constructor <;> unfold SkipTail.Writable <;> exact of_decide_eq_true (by kernel_rfl)

def result (dt : File) := Library.endpoint library opening site image dt

theorem root : result long = some
    (⟨268,Fdt.ascii "cpus",1020,1⟩,.stopped ⟨1024,1028,.child⟩) := by kernel_rfl

theorem shifted : result SkipCpusEntry.shifted = some
    (⟨284,Fdt.ascii "cpus",1036,1⟩,.stopped ⟨1040,1044,.child⟩) := by kernel_rfl

elab "extra_nops%" : term => do
  let bytes := rawBytes long
  let raw := Binary.File.pack
    (bytes.extract 0 1024 ++ word 4 ++ word 4 ++ bytes.extract 1024 bytes.size)
  return fileExpr (Edit.write (Edit.write (Edit.write raw 4 4 raw.size)
    12 4 (Fdt.word long 12 + 8)) 36 4 (Fdt.word long 36 + 8))

def padded : File := extra_nops%

theorem three : result padded = some
    (⟨268,Fdt.ascii "cpus",1020,1⟩,.stopped ⟨1032,1036,.child⟩) := by kernel_rfl

theorem shifted_rejected (n : Nat) : ¬ Reloc.Args.Verified image SkipCpusEntry.shifted n :=
  Library.no_arguments (lib := library) (fill := .zero) saved SkipCpusEntry.resources shifted n

theorem padded_branch [Board] {pa : PAddr} {fw : Nat} {high : Bool}
    (i : Input machine padded pa fw) (geom : Geometry.Suitable i.config high)
    (ok : i.tailOK image = true) (mapped : pa.toNat + padded.size ≤ 2^39) :
    ∃ n t, program.run i.config.ram KA.nodeFind (i.commonStart image) n =
      some (FindNext.failure,t) ∧ t.regs.get 10 = 0 :=
  Library.missing_branch (lib := library) (fill := .zero) saved three i geom ok mapped

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``Library.observed,``Library.Completed.tree,``Library.Completed.comparison,
      ``FindNext.Ordinary.accepts_of_tree,``Library.endpoint_sound,``Library.After.found,
      ``Library.Saved.evaluated,``Library.stopped,``Library.no_arguments,
      ``Library.missing_branch,``siteOK,``saved,``root,``shifted,``three,
      ``shifted_rejected,``padded_branch] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.TreeEndpoint
