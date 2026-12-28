import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! CPU subtrees with independently sized interrupt controller properties.
These fixtures exercise the parser. No interrupt controller or platform
is emulated. The mixed case also varies the observed MMU strings. -/
namespace M0.ControllerChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "controllers% " lengths:num,+ : term => do
  let lens := lengths.getElems.map (·.getNat)
  let dt ← match lens.size with
    | 1 => pure dt1
    | 4 => pure dt4
    | _ => throwError "expected one or four slots"
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt.size => (dt.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let mut body := raw.extract 40 624
  for n in lens, i in [:lens.size] do
    unless 0 < n do throwError "empty compatible string"
    let base := (624 + 400 * i)
    let padding := (Fdt.align4 n - n)
    let suffix := match i with
      | 1 => "39"
      | 2 => "48"
      | _ => "57"
    body := body ++ raw.extract base (base+288) ++ suffix.toUTF8 ++
      raw.extract (base+290) (base+352) ++ word n ++ raw.extract (base+356) (base+360) ++
      ByteArray.mk (Array.replicate (n-1) 97) ++ ByteArray.mk (Array.replicate (padding+1) 0) ++
      raw.extract (base+376) (base+400)
  body := body ++ raw.extract (624+400*lens.size) raw.size
  let size := 40+body.size
  let strings := size - Fdt.word dt 32
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word size ++ raw.extract 8 12 ++
    word strings ++ raw.extract 16 36 ++ word (strings - Fdt.word dt 8) ++ body)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)

def mixed : File := controllers% 23,8,15,31
def short : File := controllers% 5

example : Runtime.discover mixed = Runtime.discover dt4 := by decide +kernel
example : Runtime.discover short = Runtime.discover dt1 := by decide +kernel
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] mixed := by decide +kernel
example : Fdt.be mixed (624+408+288) 2 = 0x3339 := by kernel_rfl
example : Fdt.be mixed (624+408+392+288) 2 = 0x3438 := by kernel_rfl
example : Feature.Canonical.offsets mixed = [696,1104,1496,1896] := by kernel_rfl
example : (Family.Queries.schedule mixed .reservations).sum =
    (Family.Queries.schedule dt4 .reservations).sum := by decide +kernel

-- Neither an invalid header token nor an invalid last-property cursor
-- may be accepted as a mere variation of the ignored string data.
private def brokenToken := Family.Edit.put mixed (624+351) 0
private def brokenSize := Family.Edit.put mixed (624+355) 7
example : argsFit brokenToken = false := by kernel_rfl
example : Feature.Canonical.accepts image brokenSize [696,1104,1496,1896] = false := by kernel_rfl

derive_boot mixed as chosen, tables, initrd, ready
derive_boot short as chosenShort, tablesShort, initrdShort, readyShort

private def hw : MachineConfig := ⟨4,⟨0x80000000,128 * 2^20⟩⟩
local instance : Board := ⟨hw,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem boot : SupervisorSafety (GF := GF) image mixed 0x87e00000 0x200000 2 :=
  boot_of_layout mixed _ _ _ readyLayout (by decide +kernel)

private def stub : Reset.Args :=
  ⟨2,0x7e00,Bare.base 0x00200513 (.addi 10 0 2),Bare.base 0x07e00597 (.auipc 11 0x7e00),
    rfl,rfl,rfl,rfl⟩

theorem reset : ResetSafety (GF := GF) image mixed 0x200000 stub :=
  reset_of_layout mixed _ _ readyLayout (by decide +kernel)

end M0.ControllerChecks
