import M0.Runtime.Metadata.Mark.Call.Code
import M0.Runtime.Metadata.Mark.MetadataPage.Code

namespace M0.Runtime.Metadata.Mark.Loop

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

def rows := Select.rows ++ (Call.rows .dtb ++ (Call.rows .kernel ++ Call.rows .unknown))

theorem size : rows.length = 371 ∧ (rows.map Prod.fst).Nodup := by decide +kernel

def fullRows := rows ++ MetadataPage.fullRows

theorem fullSize : fullRows.length = 502 ∧ (fullRows.map Prod.fst).Nodup := by decide +kernel

end M0.Runtime.Metadata.Mark.Loop
