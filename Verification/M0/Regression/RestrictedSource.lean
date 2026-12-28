import Verification.M0.External
import Verification.M0.Regression.Bytes

/-! An otherwise ordinary four-slot QEMU tree has one CPU advertising
Zfh in place of Zfa. Keep this slot disabled while changing another
slot, the memory bank, hart ID and timebase. The same checked layout
must also reject attempts to enable the unsupported slot. -/

namespace M0.RestrictedChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

private def modified := Edit.write (Edit.put dt4 1252 104) 1096 5 0x6661696c00

elab "different_isa%": term => pure (M0.Regression.fileExpr modified)

def source : File := different_isa%

example : source = modified := by kernel_rfl

example : Fdt.cstr source 1096 5 = some (Fdt.ascii "fail") := by kernel_rfl
example : Fdt.cstr source 1168 121 = some
    (Fdt.ascii ("rv64imafdch_zicbom_zicboz_zicntr_zicsr_zifencei_zihintntl_zihintpause_zihpm_zawrs_" ++
     "zfh_zca_zcd_zba_zbb_zbc_zbs_sstc_svadu")) := by kernel_rfl
example : Raw.compatible dt4 source = false := by kernel_rfl
example : Feature.Canonical.accepts image source (Feature.Canonical.offsets source) = false :=
  by kernel_rfl

verify_restricted_source source as sourceFile, sourceProfile

end M0.RestrictedChecks
