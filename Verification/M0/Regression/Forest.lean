import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! A device tree need not contain a /soc bus. Exercise the direct
root walk and a nested bus, including a child with no properties. -/
namespace M0.ForestChecks
open Lean MachCSL M0.ConfigChecks M0.Runtime M0.Runtime.Reloc M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 96000000

elab "device_forest% " variant:num : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt1.size => (dt1.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let field (len key : Nat) := word 3 ++ word len ++ word key ++
    ByteArray.mk (Array.replicate (Fdt.align4 len) 0)
  let node (s : String) (fields : ByteArray) := word 1 ++ s.toUTF8 ++
    ByteArray.mk (Array.replicate (Fdt.align4 (s.utf8ByteSize+1)-s.utf8ByteSize) 0) ++
    fields ++ word 2
  let data := field 100 60
  let attrs := field 4 60 ++ field 12 6
  let extra := node "uart" ByteArray.empty
  let props := raw.extract 1420 1500
  let body := match variant.getNat with
    | 0 => props ++ word 2 ++ node "bus" data
    | 1 => props ++ word 2 ++
        node "soc" (data ++ node "unit" (attrs ++ node "port@10" attrs ++ extra))
    | 2 => word 2 ++ node "bus" (field 156 60)
    | _ => field 136 51 ++ word 2
  let strings := 1428 + body.size
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word (strings+434) ++ raw.extract 8 12 ++
    word strings ++ raw.extract 16 36 ++ word (strings-56) ++ raw.extract 40 1420 ++
    body ++ raw.extract 3900 raw.size)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)

def bus : File := device_forest% 0
def nested : File := device_forest% 1
def noProperties : File := device_forest% 2
def noDevicesAfter : File := device_forest% 3

example : Runtime.discover bus = Runtime.discover dt1 := by decide +kernel
example : Runtime.discover nested = Runtime.discover dt1 := by decide +kernel
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] nested := by decide +kernel

example : (Family.Queries.names noProperties).map (·.chosen.length) = some 0 := by kernel_rfl
example : (Family.Queries.names noDevicesAfter).map (·.following.length) = some 0 := by kernel_rfl

derive_boot noProperties as emptyChosen, emptyTables, emptyInitrd, emptyReady
derive_boot noDevicesAfter as lastChosen, lastTables, lastInitrd, lastReady
derive_boot bus as busChosen, busTables, busInitrd, busReady
derive_boot nested as chosen, tables, initrd, ready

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

theorem supervisor : SupervisorSafety (GF := GF) image nested 0x87e00000 0x200000 0 :=
  boot_of_layout nested _ _ _ readyLayout (by decide +kernel)

theorem reset : ResetSafety (GF := GF) image nested 0x200000 stub :=
  reset_of_layout nested _ _ readyLayout (by decide +kernel)

end M0.ForestChecks
