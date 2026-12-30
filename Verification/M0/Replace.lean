import Verification.M0.Format.Info
import M0.Runtime.Kspace.Table.Boot.FirstMapping

/-! Check the replacement call separately so the large console and
allocator proofs can be reused during development of the callee. -/
namespace M0.Artifact
open MachCSL M0.Runtime M0.Mapped Kspace.Table

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

theorem table_replace_symbols : image.checkSymbols (KA.tableReplaceBindings ++ KA.tableMapTailBindings) = true := by decide +kernel

/-- This includes the 59 previously checked encoder sites. -/
theorem replace_size :
    let code := Boot.mappingRows
    code.length = 246 ∧ (code.map Prod.fst).Nodup := by decide +kernel

theorem replace_instructions : codeOK image Boot.mappingRows = true := by decide +kernel

private theorem replace_layout : image.codeLayout Boot.mappingRows = true := by decide +kernel
private theorem replace_covered : (pcs Boot.mappingRows).all (fun a =>
    decide (kernelWindow.contains a 4)) = true := by decide +kernel

theorem replaceCode [Board] [BootWindow] : ExtraCode image Boot.mappingRows :=
  ⟨replace_instructions, moveCode replace_layout replace_covered,
    by decide +kernel, by decide +kernel, replace_covered⟩

end M0.Artifact
