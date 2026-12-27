import M0.Certificates.Family.Queries
import Lean

/-! Quotation instances for the file metadata and optional trace tools. -/
namespace M0.Runtime.Reloc

deriving instance Lean.ToExpr for Child.Step
deriving instance Lean.ToExpr for Child.Kind
deriving instance Lean.ToExpr for Child.Item
deriving instance Lean.ToExpr for Child.Schedule
deriving instance Lean.ToExpr for Child.Route
deriving instance Lean.ToExpr for Value
deriving instance Lean.ToExpr for Cell
deriving instance Lean.ToExpr for Cut

end M0.Runtime.Reloc
