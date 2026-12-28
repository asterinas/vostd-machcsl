import Verification.M0.Derive
import Verification.M0.Plan
import Verification.M0.Fixtures

/-! Traverse a topology node before the first CPU and an unrelated
short node after it. Neither is included in the hardware count. -/
namespace M0.TopologyFirst
open Lean MachCSL M0.Runtime M0.Runtime.Reloc Family M0.FileChecks M0.ConfigChecks
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 128000000

elab "leading_topology%" : term => do
  let raw := ByteArray.mk (Array.ofFn fun i : Fin dt1.size => (dt1.byte i).toUInt8)
  let cache := ByteArray.mk #[0,0,0,1] ++ "cache".toUTF8 ++ ByteArray.mk #[0,0,0,0,0,0,2]
  let data := MachCSL.Binary.File.pack (raw.extract 0 624 ++ raw.extract 1024 1092 ++
    raw.extract 624 1024 ++ cache ++ raw.extract 1092 raw.size)
  let p := Edit.write (Edit.write (Edit.write data 4 4 data.size)
    12 4 (Fdt.word dt1 12 + 16)) 36 4 (Fdt.word dt1 36 + 16)
  return mkApp2 (mkConst ``MachCSL.Binary.File.mk) (toExpr p.size) (toExpr p.chunks)

def target : File := leading_topology%

example : Runtime.discover target = Runtime.discover dt1 := by decide +kernel
example : (FromFile.route target).children.items.map (·.kind.delta) = [0,1,0] := by kernel_rfl
example : (Queries.names target).isSome = false := by kernel_rfl

verify_source target as verified, profile

theorem launch [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {tree : File} (ok : Raw.compatible target tree = true) (wanted reserve : Option Nat) :
    Result (GF := GF) tree wanted reserve (propose tree wanted reserve) :=
  (BootFile.of_profile profile ok).result

run_cmd do
  let deps ← Lean.collectAxioms ``launch
  let allowed ← Lean.collectAxioms ``Runtime.fromCertifiedStub
  let extra := deps.filter fun n => n == ``sorryAx || !allowed.contains n
  unless extra.isEmpty do throwError "First-child proof added dependencies {extra}"

end M0.TopologyFirst
