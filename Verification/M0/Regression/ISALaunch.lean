import Verification.M0.Regression.Collisions
import Verification.M0.Regression.ExtensionList
import Verification.M0.Regression.MissingIsa
import Verification.M0.Regression.PropertyText

/-! Optional end-to-end checks for the ISA fixtures. Link the already checked
loop to the remaining searches and both entry points without deriving it again. -/
namespace M0.Regression
open Lean Elab Command M0.Runtime M0.FileChecks

elab "link_isa_fixture " src:ident " with " proof:ident " as " name:ident : command =>
  verifyInput src #[] (mkCIdent ``VerifiedLayouts.nil) name fun file =>
    -- The count may come from an existential structural execution proof.
    certifyTraversal src file file proof (chosen := true)

end M0.Regression

namespace M0.CollisionChecks
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
link_isa_fixture tree with isa as selected
example : selectedFileCertificate.forSource.masks = selectedFileISA.masks := by kernel_rfl
run_cmd M0.Regression.audit [``selectedFile,``selected]
end M0.CollisionChecks

namespace M0.ExtensionListChecks
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
link_isa_fixture board with isa as selected
example : selectedFileCertificate.forSource.masks = selectedFileISA.masks := by kernel_rfl
run_cmd M0.Regression.audit [``selectedFile,``selected]
end M0.ExtensionListChecks

namespace M0.MissingIsaChecks
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
link_isa_fixture missing with isa as selected
example : selectedFileCertificate.forSource.masks = selectedFileISA.masks := by kernel_rfl
run_cmd M0.Regression.audit [``selectedFile,``selected]
end M0.MissingIsaChecks

namespace M0.PropertyTextChecks
set_option maxRecDepth 65536
set_option maxHeartbeats 128000000
-- The strings block moved. Require structural lookups without any
-- fixture-specific declarations. A compatible earlier proof may be reused.
link_isa_fixture padded with isa as selected
example : selectedFileCertificate.forSource.masks = selectedFileISA.masks := by kernel_rfl
run_cmd M0.Regression.audit [``selectedFile,``selected,``selectedFileTraversalEnterExists,
  ``selectedFileArgumentsExists,``selectedFileReservationsExists,``selectedFileInitrdExists]
end M0.PropertyTextChecks
