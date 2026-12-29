import Verification.M0.External
import M0.Runtime.Metadata.Borrow.Leaf.Spec
import Verification.M0.Regression.Bytes

/-! Exercise equal-length property names that require an actual byte
comparison before continuing. The CPU has no status, a longer ISA
string with a vendor extension, and two NOP tokens before END_NODE.
Both CPUs advertise Svade in place of Svadu. Only the first advertises
Zfa and only the second Zfh, so the ELF must intersect different words.
The two-cell reg properties reach the 64-bit as_usize branch. Check
all of this through the same public entry point as a new input. -/
namespace M0.CollisionChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)
open M0.Regression (rawBytes fileExpr word zeroField)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "collision_board%" : term => do
  let source := Edit.put (Edit.put (Edit.put dt2 1252 104) 1287 101) 887 101
  let raw := rawBytes source
  let fields := zeroField 4 263 ++ zeroField 0 44 ++ zeroField 0 51 ++
    zeroField 8 343 ++ zeroField 0 422
  let bytes := raw.extract 0 636 ++ fields ++ raw.extract 636 684 ++
    raw.extract 704 760 ++ word 129 ++ raw.extract 764 888 ++ "_xvendor".toUTF8 ++
    word 0 ++ raw.extract 892 916 ++ word 4 ++ word 4 ++ raw.extract 1020 raw.size
  let file := MachCSL.Binary.File.pack bytes
  let result := Edit.write (Edit.write (Edit.write file 4 4 file.size)
    12 4 (Fdt.word dt2 12 + file.size - dt2.size)) 36 4 (Fdt.word dt2 36 + file.size - dt2.size)
  let some widened := M0.Regression.twoCellIds result | throwError "bad reg fields"
  return fileExpr widened

def tree : File := collision_board%

example : Runtime.discover tree = some ⟨⟨0x80000000,2^26⟩,[0,1]⟩ := by kernel_rfl
example : (status? image tree 580, mmu? image tree 580) = (some true,some true) := by kernel_rfl

example : (Fdt.parse tree).map (fun t => (Fdt.cell tree t.cpus "#address-cells",
    t.children.filterMap fun n => (n.get "reg").map fun p => (p.off,p.len))) =
    some (some 2,[(752,8),(1048,8)]) := by kernel_rfl
example : (withId tree 1 13).bind Runtime.discover =
    some ⟨⟨0x80000000,2^26⟩,[0,13]⟩ := by kernel_rfl

-- Reject a width mismatch and an ID whose upper word would be lost by
-- the kernel's u32 conversion. Both edits preserve the token layout.
example : Runtime.discover (Edit.write tree 588 4 1) = none := by kernel_rfl
example : Runtime.discover (Edit.put tree 755 1) = none := by kernel_rfl
example : withId (Edit.put tree 755 1) 0 13 = none := by kernel_rfl
example : agrees (scanMask tree) tree (Edit.put tree 755 1) = false := by kernel_rfl

private theorem empty : VerifiedLayouts image [] := by simp [VerifiedLayouts]

verify_input tree using [] empty as selected

example : selectedPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by
  kernel_rfl

example : selectedFileISA.book.map (·.size) = [129,121] := by kernel_rfl

def masks := selectedFileCertificate.forSource.masks

example : masks = ⟨0x27e5c80011ad,0x10250010⟩ := by kernel_rfl

open M0.Runtime.Metadata.Borrow in
example : PageEntry.enabled (Leaf.byte masks.high) = true ∧
    PageEntry.enabled (Leaf.byte KernelInit.Isa.high) = false := by
  constructor <;> kernel_rfl

private def matchesScan (file : File) : Bool :=
  match selectedFileISA.visits with
  | v :: _ => v.before.getLast?.any fun (_,entry) =>
    v.scan.check selectedFileISA.book image file (probeMask tree) entry
  | [] => false

example : matchesScan tree = true := by kernel_rfl
example : matchesScan (Edit.put tree 824 0) = false := by kernel_rfl

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``selectedFile, ``selected] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.CollisionChecks
