import M0.Runtime.Metadata.Construct.Code
import M0.Runtime.Metadata.ResumeScan.Code

/-! Each interval uses the same constructor and scan. A caller
that already supplies the initial search only needs the extra rows. -/
namespace M0.Runtime.Metadata.Inventory
open MachCSL M0.Early

def extra := Construct.rows ++ ResumeScan.extra
def rows := Construct.rows ++ ResumeScan.rows

theorem size : extra.length = 121 ∧ rows.length = 193 ∧
    (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Inventory
