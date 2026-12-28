import Verification.M0.Observed
import Verification.M0.Fixtures

/-! Remove the 68-byte cpu-map subtree. Keep the strings block at the
same alignment by adding four bytes of padding after the structure. -/
namespace M0.NoMap
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "without_topology%" : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt1.size => (dt1.byte i).toUInt8)
  let k := Fdt.word dt1 12
  let data := MachCSL.Binary.File.pack (raw.extract 0 1024 ++ raw.extract 1092 k ++
    ByteArray.mk #[0,0,0,0] ++ raw.extract k raw.size)
  let p := Edit.write (Edit.write (Edit.write data 4 4 data.size)
    12 4 (k-64)) 36 4 (Fdt.word dt1 36 - 68)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr p.size) (toExpr p.chunks)

def target : File := without_topology%

example : Runtime.discover target = Runtime.discover dt1 := by decide +kernel
example : (FromFile.route target).children.items.length = 1 := by kernel_rfl
example : Feature.Canonical.accepts image target (Feature.Canonical.offsets target) = false :=
  by kernel_rfl

end M0.NoMap
