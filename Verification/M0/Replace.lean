import Verification.M0.Format.Info
import M0.Runtime.Kspace.Table.Boot.Fetch

/-! The startup program already checks all the reserved sites. Project
the replacement and loop instructions from that single ELF check. -/
namespace M0.Artifact
open MachCSL M0.Runtime M0.Mapped Kspace.Table

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

theorem table_replace_symbols : image.checkSymbols (KA.tableReplaceBindings ++ KA.tableMapTailBindings) = true := by decide +kernel

/-- This includes the 59 previously checked encoder sites. -/
theorem replace_size :
    let code := Boot.mappingRows
    code.length = 246 ∧ (code.map Prod.fst).Nodup := by decide +kernel

theorem replace_instructions [Board] [BootWindow] : codeOK image Boot.mappingRows = true :=
  Early.codeOK_subset image consoleCode.programCode.instructions (fun _ h => Boot.firstSites h)

theorem loop_instructions [Board] [BootWindow] : codeOK image DirectMap.Loop.rows = true :=
  Early.codeOK_subset image consoleCode.programCode.instructions (fun _ h => Boot.loopSites h)

end M0.Artifact
