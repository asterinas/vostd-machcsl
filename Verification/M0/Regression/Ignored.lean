import M0.Certificates.Family.PayloadProfile
import Verification.M0.External
import Verification.M0.Regression.Bytes

/-! The ISA intersection and the processor count use different CPU
filters. Three CPUs contribute to the mask but are not counted. -/
namespace M0.IgnoredChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)
open M0.Regression (fileExpr nodeBytes rawBytes word)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

-- CPU 1 has type "gpu" and zfb in place of zfa. CPU 2 lacks reg and
-- CPU 3 lacks device_type. The two hidden keys now point to "model".
-- An unrelated device between the fourth CPU and cpu-map has empty
-- leaves and a nested cpu@9. Neither contributes a hart. The first
-- initrd bound is present, but the other has an unsupported length.
-- Both calls to parse_initramfs_range must therefore return None.
elab "ignored_board%" : term => do
  let src := Edit.write (Edit.write (Edit.put (Edit.put dt4 1064 103) 1252 98) 1476 4 0) 1860 4 0
  let branch := nodeBytes "local-topology@100" (nodeBytes "gpu" ByteArray.empty ++
    nodeBytes "bus" (nodeBytes "cpu@9" ByteArray.empty))
  let k := Fdt.word src 32
  let first := "linux,initrd-start\x00".toUTF8
  let names := first ++ "linux,initrd-end\x00".toUTF8
  let props := word 3 ++ word 8 ++ word k ++ word 0 ++ word 0x81000000 ++
    word 3 ++ word 3 ++ word (k+first.size) ++ word 0x81000000
  let bytes := rawBytes src
  let adjust := fun off => word (Fdt.word src off + branch.size + props.size)
  let raw := bytes.extract 0 4 ++ word (src.size+branch.size+props.size+names.size) ++
    bytes.extract 8 12 ++ adjust 12 ++ bytes.extract 16 32 ++ word (k+names.size) ++
    adjust 36 ++ bytes.extract 40 2224 ++ branch ++ bytes.extract 2224 2716 ++ props ++
    bytes.extract 2716 src.size ++ names
  return fileExpr (MachCSL.Binary.File.pack raw)

def board : File := ignored_board%

-- A different width is also skipped. A malformed ID must not be
-- treated as an absent ID: the kernel would try to unwrap it.
def short : File := Edit.write dt4 1064 4 0x63700000
def invalid : File := Edit.write dt4 1072 4 3

example : (Fdt.parse board).map (fun t => (t.children.filter (·.named "cpu")).map fun n =>
    ((Fdt.usableHart board n).isSome,Fdt.hartId board n)) =
    some [(true,some 0),(true,none),(true,none),(true,none)] := by kernel_rfl
example : Runtime.discover board = some ⟨⟨0x80000000,2^27⟩,[0]⟩ := by kernel_rfl
example : (acceptsCpu image short 980,rejectsCpu image short 980) = (false,true) := by kernel_rfl
example : (acceptsCpu image invalid 980,rejectsCpu image invalid 980) = (false,false) := by kernel_rfl
example : Runtime.discover invalid = none := by kernel_rfl

private theorem empty : VerifiedLayouts image [] := by simp [VerifiedLayouts]

verify_input board using [] empty as selected

example : selectedPlan.any (fun p => p.supervisor.isSome && p.reset.isSome) = true := by
  kernel_rfl
example : selectedFileISA.visits.map (·.scan.index) = [0,1,0,0] := by kernel_rfl
-- The disabled zfa bit reflects CPU 1's ISA, even though it is not counted.
example : selectedFileCertificate.forSource.masks =
    ⟨0x27e5c80011ad,0x20250010⟩ := by kernel_rfl

-- The chosen end has a three-byte payload. The parser rejects its
-- width before reading the value. Check the full patch profile once
-- and quantify over every replacement of every protected payload.
private theorem profile : Payloads.Profile image board selectedFileCertificate.route.children :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel,by kernel_rfl⟩

theorem patched (xs : List (Payloads.Update board)) :
    Runtime.discover (Payloads.patch board xs) = Runtime.discover board ∧
      BootFile (Payloads.patch board xs) :=
  ⟨profile.resources xs,profile.file (c := selectedFileCertificate) xs⟩

def endValue (n : Fin (256^3)) : Payloads.Update board :=
  ⟨⟨2816,3⟩,by decide +kernel,by decide +kernel,by decide +kernel,n⟩

theorem arbitraryEnd (n : Fin (256^3)) :
    Fdt.be ((endValue n).apply board) 2816 3 = n ∧ BootFile ((endValue n).apply board) :=
  ⟨(endValue n).read (by unfold Edit.packed; decide +kernel) rfl,(patched [endValue n]).2⟩

run_cmd do
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  for name in [``selectedFile,``selected,``patched,``arbitraryEnd] do
    let deps ← Lean.collectAxioms name
    let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
    unless extra.isEmpty do throwError "{name} added proof dependencies {extra}"

end M0.IgnoredChecks
