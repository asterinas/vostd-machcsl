import Verification.M0.Regression.Board
import Verification.M0.BootProof
import Verification.M0.Regression.Bytes

/-! Both launch checks for edited device trees.
Each case supplies its own expected address, firmware size and boot hart. -/
namespace M0.Regression
open Lean MachCSL M0.Runtime M0.FileChecks
open M0.Artifact (image)

/-- Keep both entry points as named theorems so extensions can reuse a fixture. -/
macro "check_launch " dt:ident layout:ident " at " pa:num fw:num hart:num
    " via " stub:ident " as " sup:ident ", " reset:ident : command =>
  `(
    theorem $sup {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
        SupervisorSafety (GF := GF) image $dt $pa $fw $hart :=
      boot_of_layout $dt _ _ _ $layout (by decide +kernel)

    theorem $reset {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx] :
        ResetSafety (GF := GF) image $dt $fw $stub :=
      reset_of_layout $dt _ _ $layout (by decide +kernel)
  )

end M0.Regression
