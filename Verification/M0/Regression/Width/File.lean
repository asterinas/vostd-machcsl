import Verification.M0.Replay
import Verification.M0.Fixtures
namespace M0.WidthProbe
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family Family.Queries Pattern.Sweep M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

/-- An extra vendor extension increases the property width, CPU
subtree length and the addresses of all following tokens by eight. -/
elab "wider_isa%" : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt1.size => (dt1.byte i).toUInt8)
  let data := MachCSL.Binary.File.pack (raw.extract 0 888 ++ "_xfoobar".toUTF8 ++ raw.extract 888 raw.size)
  let p := Edit.write (Edit.write (Edit.write (Edit.write data 4 4 data.size)
    12 4 (Fdt.word dt1 12 + 8)) 36 4 (Fdt.word dt1 36 + 8)) 760 4 129
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr p.size) (toExpr p.chunks)

def target : File := wider_isa%

example : Runtime.discover target = Runtime.discover dt1 := by decide +kernel
example : target.size = dt1.size + 8 := by kernel_rfl
example : argsFit target = false := by kernel_rfl
example : Pattern.covered image target (FromFile.route target).children.items true = false :=
  by kernel_rfl

end M0.WidthProbe
