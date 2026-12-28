import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! Change the length, count and order of /chosen properties.
In particular the first lookup can end with a name other than rng-seed.
Both reservation passes enter /soc at its new location. -/
namespace M0.ChosenChecks
open Lean MachCSL M0.ConfigChecks M0.Runtime M0.Runtime.Reloc M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "chosen_variant% " more:num : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt1.size => (dt1.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let prop (len key : Nat) := word 3 ++ word len ++ word key ++
    ByteArray.mk (Array.replicate (Fdt.align4 len) 0)
  let extras := word 3 ++ word 4 ++ word 217 ++ word 99 ++ prop 60 51
  let props := (if more.getNat == 0 then ByteArray.empty else extras) ++
    word 3 ++ word 25 ++ word 422 ++ "/soc/serial@10000000".toUTF8 ++ ByteArray.mk (Array.replicate 8 0)
  let strings := Fdt.word dt1 12 + props.size - 80
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word (strings+434) ++
    raw.extract 8 12 ++ word strings ++ raw.extract 16 36 ++ word (strings-56) ++
    raw.extract 40 1420 ++ props ++ raw.extract 1500 raw.size)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)

def single : File := chosen_variant% 0
def several : File := chosen_variant% 1

example : Runtime.discover single = Runtime.discover dt1 := by decide +kernel
example : Runtime.discover several = Runtime.discover dt1 := by decide +kernel
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] several := by decide +kernel

derive_boot single as oneChosen, oneTables, oneInitrd, oneReady
derive_boot several as chosen, tables, initrd, ready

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

theorem supervisor : SupervisorSafety (GF := GF) image several 0x87e00000 0x200000 0 :=
  boot_of_layout several _ _ _ readyLayout (by decide +kernel)

theorem reset : ResetSafety (GF := GF) image several 0x200000 stub :=
  reset_of_layout several _ _ readyLayout (by decide +kernel)

end M0.ChosenChecks
