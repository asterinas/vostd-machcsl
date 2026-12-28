import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! Exercise both the zero-iteration exit from the root device loop
and an alternate device list. The first replacement node is empty.
The last node has neither the name nor the fields of the old flash. -/
namespace M0.RootChecks
open Lean MachCSL M0.ConfigChecks M0.Runtime M0.Runtime.Reloc M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

elab "root_devices% " keep:num : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt1.size => (dt1.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let field (len key : Nat) := word 3 ++ word len ++ word key ++
    ByteArray.mk (Array.replicate (Fdt.align4 len) 0)
  let node (s : String) (fields : ByteArray) := word 1 ++ s.toUTF8 ++
    ByteArray.mk (Array.replicate (Fdt.align4 (s.utf8ByteSize+1)-s.utf8ByteSize) 0) ++
    fields ++ word 2
  let devices := if keep.getNat == 0 then ByteArray.empty else
    node "uart@10" ByteArray.empty ++ node "other" (field 4 60 ++ field 12 6)
  let strings := Fdt.word dt1 12 - 312 + devices.size
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word (strings+434) ++ raw.extract 8 12 ++
    word strings ++ raw.extract 16 36 ++ word (strings-56) ++ raw.extract 40 1096 ++
    devices ++ raw.extract 1408 raw.size)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)

def noneBefore : File := root_devices% 0
def devices : File := root_devices% 1

example : Runtime.discover noneBefore = Runtime.discover dt1 := by decide +kernel
example : Runtime.discover devices = Runtime.discover dt1 := by decide +kernel
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] devices := by decide +kernel

derive_boot noneBefore as onlyChosen, onlyTables, onlyInitrd, onlyReady
derive_boot devices as chosen, tables, initrd, ready

private def hw : MachineConfig := ⟨1,⟨0x80000000,128 * 2^20⟩⟩
local instance : Board := ⟨hw,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

private def stub : Reset.Args :=
  ⟨0,0x7e00,Bare.base 0x00000513 (.addi 10 0 0),Bare.base 0x07e00597 (.auipc 11 0x7e00),
    rfl,rfl,rfl,rfl⟩

theorem supervisor : SupervisorSafety (GF := GF) image devices 0x87e00000 0x200000 0 :=
  boot_of_layout devices _ _ _ readyLayout (by decide +kernel)

theorem reset : ResetSafety (GF := GF) image devices 0x200000 stub :=
  reset_of_layout devices _ _ readyLayout (by decide +kernel)

end M0.RootChecks
