import Verification.M0.BootProof
import Verification.M0.DeviceTree

/-! Check a file-driven boot proof. The term elaborators split large
reductions into local equalities. No cut table is part of the interface. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime M0.Runtime.Reloc
open Family.Queries

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

open M0.Artifact (image code)
def dt : File := required_tree%

derive_boot dt as chosen, tables, initrd, ready

open Family.FromFile

section
variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC}
    {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

theorem supervisor (fits : deviceFits machine image dt pa fw hid (harts dt) = true) :
    SupervisorSafety (GF := GF) image dt pa fw hid :=
  ready.supervisor code.onBoard fits

theorem reset (fits : stubFits machine image dt fw a (harts dt) = true) :
    ResetSafety (GF := GF) image dt fw a :=
  ready.reset code.onBoard fits

end

end M0.FileChecks
