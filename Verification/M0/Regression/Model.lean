import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! Move the memory tuple and the first CPU by resizing five properties
independently. Include both multi-byte lengths and a model occupying
just one aligned word. The test strings carry no device semantics. -/
namespace M0.ModelChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "root_widths% " ca:num model:num power:num restart:num bus:num : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt2.size => (dt2.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let field (pos len : Nat) :=
    let pad := Fdt.align4 len
    raw.extract pos (pos+4) ++ word len ++ raw.extract (pos+8) (pos+12) ++
      ByteArray.mk (Array.replicate (len-1) 97) ++ ByteArray.mk (Array.replicate (pad-len+1) 0)
  let body := field 96 ca.getNat ++ field 124 model.getNat ++
    raw.extract 156 220 ++ field 220 power.getNat ++
    raw.extract 248 312 ++ field 312 restart.getNat ++
    raw.extract 340 448 ++ field 448 bus.getNat
  let adjust (v : Nat) := word (v + body.size - (488-96))
  let bytes := raw.extract 0 4 ++ adjust dt2.size ++ raw.extract 8 12 ++
    adjust (Fdt.word dt2 12) ++ raw.extract 16 36 ++ adjust (Fdt.word dt2 36) ++
    raw.extract 40 96 ++ body ++ raw.extract 488 raw.size
  let file := MachCSL.Binary.File.pack bytes
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)

def moved : File := root_widths% 257 262 5 21 265
def shortModel : File := root_widths% 10 6 16 14 25

example : Runtime.discover moved = Runtime.discover dt2 := by decide +kernel
example : Runtime.discover shortModel = Runtime.discover dt2 := by decide +kernel
example : Geometry.DecodeRoute.offset moved = some 1272 := by kernel_rfl
example : Geometry.DecodeRoute.offset shortModel = some 528 := by kernel_rfl
example : Fdt.word moved 8 = Fdt.word dt2 8 := by kernel_rfl
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] moved := by decide +kernel

derive_boot shortModel as tinyChosen, tinyTables, tinyInitrd, tinyReady
derive_boot moved as chosen, tables, initrd, ready

private def hw : MachineConfig := ⟨2,⟨0x80000000,64 * 2^20⟩⟩
local instance : Board := ⟨hw,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem boot : SupervisorSafety (GF := GF) image moved 0x83e00000 0x200000 1 :=
  boot_of_layout moved _ _ _ readyLayout (by decide +kernel)

private def stub : Reset.Args :=
  ⟨1,0x3e00,Bare.base 0x00100513 (.addi 10 0 1),Bare.base 0x03e00597 (.auipc 11 0x3e00),
    rfl,rfl,rfl,rfl⟩

theorem reset : ResetSafety (GF := GF) image moved 0x200000 stub :=
  reset_of_layout moved _ _ readyLayout (by decide +kernel)

end M0.ModelChecks
