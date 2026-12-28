import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! Replace every child of /soc and change the parent properties.
The two files contain no PLIC, CLINT or virtio nodes. These checks
concern the boot-time lookups and do not model the devices. -/
namespace M0.SoCChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "soc_children% " count:num : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt2.size => (dt2.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let prop (key n : Nat) := word 3 ++ word 4 ++ word key ++ word n
  let mut body := prop 29 2 ++ prop 17 2 ++ word 3 ++ word 6 ++ word 6 ++
    "local".toUTF8 ++ ByteArray.mk #[0,0,0] ++ word 3 ++ word 0 ++ word 44
  for j in [:count.getNat] do
    let name := ("unit@" ++ toString (10+j)).toUTF8
    body := body ++ word 1 ++ name ++ ByteArray.mk #[0] ++ prop 217 (99+j) ++ word 2
  let strBase := 1944 + body.size + 12
  let file := MachCSL.Binary.File.pack (raw.extract 0 4 ++ word (strBase+434) ++ raw.extract 8 12 ++
    word strBase ++ raw.extract 16 36 ++ word (strBase-56) ++ raw.extract 40 1944 ++ body ++
    raw.extract 4360 raw.size)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)
def solo : File := soc_children% 1
def trio : File := soc_children% 3


example : Runtime.discover solo = Runtime.discover dt2 := by decide +kernel
example : Runtime.discover trio = Runtime.discover dt2 := by decide +kernel
example : (Family.Queries.names solo).map (·.suffixBlocks) = some 425 := by kernel_rfl
example : (Family.Queries.names trio).map (·.suffixBlocks) = some 663 := by kernel_rfl
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] trio := by decide +kernel

derive_boot solo as chosenOne, tablesOne, initrdOne, readyOne
derive_boot trio as chosen, tables, initrd, ready

private def hw : MachineConfig := ⟨2,⟨0x80000000,64 * 2^20⟩⟩
local instance : Board := ⟨hw,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem boot : SupervisorSafety (GF := GF) image trio 0x83e00000 0x200000 1 :=
  boot_of_layout trio _ _ _ readyLayout (by decide +kernel)

private def stub : Reset.Args :=
  ⟨1,0x3e00,Bare.base 0x00100513 (.addi 10 0 1),Bare.base 0x03e00597 (.auipc 11 0x3e00),
    rfl,rfl,rfl,rfl⟩

theorem reset : ResetSafety (GF := GF) image trio 0x200000 stub :=
  reset_of_layout trio _ _ readyLayout (by decide +kernel)

end M0.SoCChecks
