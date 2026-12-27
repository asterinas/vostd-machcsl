import Verification.M0.BootProof
import Verification.M0.Fixtures

/-! A new slot count with the same ELF. Remove the fourth CPU, its
core and both of its interrupt descriptors from the four-slot dump.
The resulting file is a synthetic regression input. -/
namespace M0.LayoutChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc M0.ConfigChecks M0.FileChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000

elab "three_slots%" : term => do
  let b := ByteArray.mk (Array.ofFn fun i : Fin dt4.size => (dt4.byte i).toUInt8)
  let word (v : Nat) := ByteArray.mk #[(v >>> 24).toUInt8,(v >>> 16).toUInt8,
    (v >>> 8).toUInt8,v.toUInt8]
  let file := MachCSL.Binary.File.pack (b.extract 0 4 ++ word 5270 ++ b.extract 8 12 ++
    word 4836 ++ b.extract 16 36 ++ word 4780 ++ b.extract 40 1824 ++
    b.extract 2224 2348 ++ b.extract 2380 4956 ++ word 48 ++
    b.extract 4960 5012 ++ b.extract 5028 5144 ++ word 48 ++
    b.extract 5148 5200 ++ b.extract 5216 b.size)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr file.size) (toExpr file.chunks)

def three : File := three_slots%

example : Runtime.discover three = some ⟨⟨0x80000000,128 * 2^20⟩,[0,1,2]⟩ := by decide +kernel
example : ¬ Runtime.SupportedDTB [dt1,dt2,dt4,dt8] three := by decide +kernel

derive_boot three as chosen, tables, initrd, ready

private def hw : MachineConfig := ⟨3,⟨0x80000000,128 * 2^20⟩⟩
local instance : Board := ⟨hw,
  ⟨⟨by decide,by decide,⟨by decide,by decide⟩,by decide⟩,by decide,by decide,by decide⟩⟩
local instance : Reset.StubWindow where
  below := by decide
  covered := ⟨by decide,by decide⟩
  base := rfl

variable {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem boot : SupervisorSafety (GF := GF) image three 0x87e00000 0x200000 2 :=
  boot_of_layout three _ _ _ readyLayout (by decide +kernel)

private def stub : Reset.Args :=
  ⟨2,0x7e00,Bare.base 0x00200513 (.addi 10 0 2),Bare.base 0x07e00597 (.auipc 11 0x7e00),
    rfl,rfl,rfl,rfl⟩

theorem reset : ResetSafety (GF := GF) image three 0x200000 stub :=
  reset_of_layout three _ _ readyLayout (by decide +kernel)

-- Check the first variable header in isolation so that a failing parser
-- cannot conceal a missing property bound or name check.
local instance : Stack.Window := Stack.Window.deep
private def nodes := (Family.Queries.names three).get (by kernel_rfl)
private def coord := (Family.Queries.bindings three nodes).get (by kernel_rfl)
private def headerOK (dt : File) :=
  ((Family.Queries.Property.plan dt (Discover.data image dt)).apply
    (Reservations.middleRest.piece.final.cut coord.normal)).isSome

example : headerOK three = true := by kernel_rfl
example : headerOK (Family.Edit.put three 4524 1) = false := by kernel_rfl
example : headerOK (Family.Edit.put three 4531 12) = false := by kernel_rfl

end M0.LayoutChecks
