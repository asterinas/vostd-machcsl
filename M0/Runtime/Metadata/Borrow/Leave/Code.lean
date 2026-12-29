import M0.Runtime.Metadata.Borrow.Restore.Code

namespace M0.Runtime.Metadata.Borrow.Leave
open MachCSL M0.Early

def rows := Unlock.rows ++ Guard.releaseRows ++ Restore.rows

theorem size : rows.length = 36 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Borrow.Leave
