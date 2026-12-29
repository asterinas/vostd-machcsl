import Verification.M0.External
import Verification.M0.Regression.Bytes

/-! An all-disabled four-slot tree. The first CPU lacks a riscv,isa
property, the second advertises Zfh, and the rest advertise Zfa. A
later slot must supply the representative. -/

namespace M0.RestrictedChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def modified :=
  Feature.Canonical.edit (fun _ => false)
    (Edit.put (Edit.write dt4 764 4 51) 1252 104) (Feature.Canonical.offsets dt4)

elab "different_isa%": term => pure (M0.Regression.fileExpr modified)

def source : File := different_isa%

example : source = modified := by kernel_rfl

theorem empty : Runtime.discover source = some ⟨⟨0x80000000,2^27⟩,[]⟩ := by kernel_rfl
example : Fdt.cstr source 696 5 = some (Fdt.ascii "fail") := by kernel_rfl
example : (Fdt.parse source).map (fun t => (t.children.filter (·.named "cpu")).map
    (fun n => (n.get "riscv,isa").map (·.off))) =
    some [none,some 1168,some 1568,some 1968] := by kernel_rfl
example : Fdt.cstr source 1168 121 = some
    (Fdt.ascii ("rv64imafdch_zicbom_zicboz_zicntr_zicsr_zifencei_zihintntl_zihintpause_zihpm_zawrs_" ++
     "zfh_zca_zcd_zba_zbb_zbc_zbs_sstc_svadu")) := by kernel_rfl
example : Raw.compatible dt4 source = false := by kernel_rfl
example : Feature.Canonical.accepts image source (Feature.Canonical.offsets source) = false :=
  by kernel_rfl

verify_restricted_source source as sourceFile, sourceProfile

end M0.RestrictedChecks
