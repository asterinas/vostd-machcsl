import Verification.M0.External
import Verification.M0.Regression.Bytes

/-! Exercise the ELF's modern per-hart extension-list branch. -/
namespace M0.ExtensionListChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)
open M0.Regression (rawBytes fileExpr word)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def withList (dt : File) (index : Nat) (payload : ByteArray) (keepLegacy : Bool) : Option File := do
  let tree ← Fdt.parse dt
  let cpu ← (tree.children.filter (·.named "cpu"))[index]?
  let isa ← cpu.get "riscv,isa"
  let data := rawBytes dt
  let key := "riscv,isa-extensions\x00".toUTF8
  let prop := word 3 ++ word payload.size ++ word (Fdt.word dt 32) ++ payload ++
    ByteArray.mk (Array.replicate (Fdt.align4 payload.size - payload.size) 0)
  let start := isa.off - 12
  let stop := if keepLegacy then start else isa.off + Fdt.align4 isa.len
  let adjust := fun k => word (k + prop.size - (stop-start))
  let file := data.extract 0 4 ++ adjust (dt.size + key.size) ++ data.extract 8 12 ++
    adjust (Fdt.word dt 12) ++ data.extract 16 32 ++ word (Fdt.word dt 32 + key.size) ++
    adjust (Fdt.word dt 36) ++ data.extract 40 start ++ prop ++ data.extract stop dt.size ++ key
  return MachCSL.Binary.File.pack file

-- At the first CPU the legacy string is still present. At the second
-- it has been removed. The kernel must prefer the new property, ignore
-- empty, unknown and repeated names, and reuse a single list proof.
private def names := "i\x00m\x00a\x00f\x00d\x00c\x00svade\x00xvendor\x00i\x00\x00zicsr\x00zifencei\x00".toUTF8

private def pair := do
  let first ← withList dt2 0 names true
  withList first 1 names false

elab "list_board%" : term => do
  let some tree := pair | throwError "Missing CPU or ISA property"
  return fileExpr tree

def board : File := list_board%

example : (Fdt.parse board).map (fun t => t.children.filterMap fun n =>
    (n.get "riscv,isa-extensions").map fun p => (p.off,p.len,(n.get "riscv,isa").isSome)) =
    some [(768,44,true),(1224,44,false)] := by kernel_rfl

example : Runtime.discover board = some ⟨⟨0x80000000,2^26⟩,[0,1]⟩ := by kernel_rfl

private theorem empty : VerifiedLayouts image [] := by simp [VerifiedLayouts]

verify_input board using [] empty as selected

example : selectedPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by
  kernel_rfl

example : selectedFileISA.book.map (fun s => (s.isList,s.size)) = [(true,44)] := by kernel_rfl
example : selectedFileISA.visits.map (·.scan.index) = [0,0] := by kernel_rfl
example : selectedFileCertificate.forSource.masks =
    ⟨0x3000000112d,0x10000000⟩ := by kernel_rfl

-- The two uses have different addresses but share only a proof. Each
-- property must still satisfy the byte checks at its own address.
private def matchesScan (dt : File) (index : Nat) : Bool :=
  selectedFileISA.visits[index]?.any fun v =>
    v.before.getLast?.any fun (_,entry) =>
      v.scan.check selectedFileISA.book image dt (probeMask board) entry

example : matchesScan board 0 && matchesScan board 1 := by kernel_rfl
example : matchesScan (Edit.put board 768 0) 0 = false := by kernel_rfl
example : matchesScan (Edit.put board 1224 0) 1 = false := by kernel_rfl

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``selectedFile,``selected] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.ExtensionListChecks
