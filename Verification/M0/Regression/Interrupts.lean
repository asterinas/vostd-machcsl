import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! Sibling properties, addresses and node names can change together.
These parser tests make no claim about interrupt routing. -/
namespace M0.InterruptChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)
open Family.Queries

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "skip_properties%" : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt2.size => (dt2.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let strBase := Fdt.word dt2 12 - 56
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word (dt2.size-56) ++ raw.extract 8 12 ++
    word strBase ++ raw.extract 16 36 ++ word (strBase-56) ++ raw.extract 40 4028 ++
    word 3 ++ word 36 ++ raw.extract 4096 4132 ++ word 0 ++ raw.extract 4132 raw.size)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)
def dropped : File := skip_properties%

elab "other_sibling% " label:str : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt2.size => (dt2.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let name := label.getString.toUTF8
  let full := Fdt.align4 (name.size+1)
  let strings := Fdt.word dt2 12 - 16 + full
  -- Move interrupt-controller and #interrupt-cells across the node
  -- boundary and reverse the remaining pair of properties.
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word (dt2.size-16+full) ++
    raw.extract 8 12 ++ word strings ++ raw.extract 16 36 ++ word (strings-56) ++
    raw.extract 40 4132 ++ raw.extract 4188 4204 ++ raw.extract 4144 4188 ++
    raw.extract 4220 4228 ++ name ++ ByteArray.mk (Array.replicate (full-name.size) 0) ++
    raw.extract 4132 4144 ++ raw.extract 4204 4220 ++ raw.extract 4244 raw.size)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)
def moved : File := other_sibling% "vendor-timer0@2000000"
def small : File := other_sibling% "timer@2"

example : Runtime.discover dropped = Runtime.discover dt2 := by decide +kernel
example : Runtime.discover moved = Runtime.discover dt2 := by decide +kernel
example : ((names dropped).bind (·.positions)).map (fun p => p.siblings[12]!.fields.length) = some 5 := by kernel_rfl
example : ((names moved).bind (·.positions)).map (fun x =>
    (x.siblings[12]!.fields.length,x.siblings[13]!.label.bytes.length,x.siblings[13]!.fields.length)) =
    some (6,21,5) := by kernel_rfl
example : (names small).map (·.suffixBlocks) = some 6152 := by kernel_rfl
example : (names moved).map (·.suffixBlocks) = some 6178 := by kernel_rfl

derive_boot dropped as chosenFirst, tablesFirst, initrdFirst, readyFirst
derive_boot moved as chosen, tables, initrd, ready
example : reserveFit small = true := by check_reservations small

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

end M0.InterruptChecks
