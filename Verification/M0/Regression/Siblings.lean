import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! No interrupts-extended property is present in this suffix. The
first file ends immediately after the PLIC. The second adds three
leaf siblings with one property each. These inputs test the traversal
and its caller, independently of any interrupt hardware. -/
namespace M0.SiblingChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "flat_tail% " siblings:num : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt2.size => (dt2.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let mut body := word 3 ++ word 12 ++ word 60 ++ word 0 ++ word 1 ++ word 2 ++ word 2
  for j in [:siblings.getNat] do
    let name := ("test@" ++ toString (10+j)).toUTF8
    body := body ++ word 1 ++ name ++ ByteArray.mk #[0] ++
      word 3 ++ word 4 ++ word 217 ++ word (99+j) ++ word 2
  let strBase := 4028 + body.size + 12
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word (strBase+434) ++ raw.extract 8 12 ++
    word strBase ++ raw.extract 16 36 ++ word (strBase-56) ++ raw.extract 40 4028 ++ body ++
    raw.extract 4360 raw.size)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)
def singleNode : File := flat_tail% 0
def moreNodes : File := flat_tail% 3

example : Runtime.discover singleNode = Runtime.discover dt2 := by decide +kernel
example : Runtime.discover moreNodes = Runtime.discover dt2 := by decide +kernel
example : (Family.Queries.names singleNode).map (·.suffixBlocks) = some 5356 := by kernel_rfl
example : (Family.Queries.names moreNodes).map (·.suffixBlocks) = some 5713 := by kernel_rfl
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] moreNodes := by decide +kernel

derive_boot singleNode as chosenOne, tablesOne, initrdOne, readyOne
derive_boot moreNodes as chosen, tables, initrd, ready

private def hw : MachineConfig := ⟨2,⟨0x80000000,64 * 2^20⟩⟩
local instance : Board := ⟨hw,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem boot : SupervisorSafety (GF := GF) image moreNodes 0x83e00000 0x200000 1 :=
  boot_of_layout moreNodes _ _ _ readyLayout (by decide +kernel)

private def stub : Reset.Args :=
  ⟨1,0x3e00,Bare.base 0x00100513 (.addi 10 0 1),Bare.base 0x03e00597 (.auipc 11 0x3e00),
    rfl,rfl,rfl,rfl⟩

theorem reset : ResetSafety (GF := GF) image moreNodes 0x200000 stub :=
  reset_of_layout moreNodes _ _ readyLayout (by decide +kernel)

end M0.SiblingChecks
