import M0.Runtime.WordCopy.Code
import M0.Runtime.Format.Info

/-! The console certificate already includes every memcpy block.
No copy-specific ELF window is needed at a new call site. -/
namespace M0.Runtime.WordCopy
open MachCSL M0.Early Format Blocks

set_option maxRecDepth 65536
set_option maxHeartbeats 2900000

theorem windows : rows ⊆ Console.program.rows := by
  have part (p : Replay.Piece) (found : toWriter.lookup p.pc = some p) :
      p.rows ⊆ Console.program.rows :=
    fun _ h => by
      rw [Console.program,Replay.Program.rows_reserve]
      exact List.mem_append_left _ ((Replay.Program.selected found).2 _ h)
  simp only [rows,sites,initial,head,prepare,body,final,code,List.map_append]
  change ((((memcpy_at0.rows ++ memcpyImpl_at0.rows) ++ memcpyImpl_at3.rows) ++
    (memcpyImpl_at16.rows ++ (memcpyImpl_at44.rows ++ memcpyImpl_at45.rows))) ++
    memcpyImpl_at46.rows) ++ ((memcpyImpl_at51.rows ++ memcpyImpl_at106.rows) ++
    memcpyImpl_at116.rows) ⊆ _
  simp only [List.append_subset]
  repeat' constructor
  all_goals apply part; kernel_rfl

end M0.Runtime.WordCopy
