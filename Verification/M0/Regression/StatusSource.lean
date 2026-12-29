import Verification.M0.External
import Verification.M0.Regression.Bytes

/-! Use one DTB for four CPU status paths. Both a long failure code
and a vendor mmu-type exercise the wide ASCII loop. The code checks
whether mmu-type differs from riscv,none. It does not validate a
platform's support for that spelling. Both ok and okay stay editable. -/
namespace M0.StatusChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)
open M0.Regression (rawBytes fileExpr word)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "mixed_status_board%" : term => do
  let raw := rawBytes dt4
  let file := MachCSL.Binary.File.pack (raw.extract 0 688 ++ word 24 ++ raw.extract 692 696 ++
    "fail-device-unavailable".toUTF8.push 0 ++ raw.extract 704 1088 ++ word 3 ++ raw.extract 1092 1096 ++
    "ok".toUTF8 ++ ByteArray.mk #[0,0] ++ raw.extract 1104 1296 ++ word 18 ++
    raw.extract 1300 1304 ++ "riscv,sv57-vendor".toUTF8 ++ ByteArray.mk #[0,0,0] ++
    raw.extract 1316 1484 ++ raw.extract 1504 raw.size)
  return fileExpr file

def source : File := mixed_status_board%

example : source.size = dt4.size := by kernel_rfl
example : Runtime.discover source = some ⟨⟨0x80000000,2^27⟩,[1,2,3]⟩ := by kernel_rfl
example : Feature.Canonical.offsets source = [] := by kernel_rfl
example : (Fdt.parse source).map (fun t =>
    (t.children.filter (·.named "cpu")).map (fun node =>
      (node.get "status").map fun p => (p.off,p.len))) =
    some [some (696,24),some (1112,3),none,some (1896,5)] := by kernel_rfl

verify_restricted_source source as sourceFile, sourceProfile

-- The absent and editable slots have the same ISA bytes and alignment.
-- Check their extension loop once, despite their different status paths.
example : sourceProfileISA.steps.filterMap
    (fun | .choice r => some (r.pos,r.width.size) | _ => none) = [(1112,3),(1896,5)] := by kernel_rfl
example : sourceProfileISA.book.length = 2 := by kernel_rfl
example : sourceProfileISA.steps.filterMap
    (fun | .scan s => some s.index | .choice r => r.scan.map (·.index) | _ => none) =
    [0,1,1] := by kernel_rfl

end M0.StatusChecks
