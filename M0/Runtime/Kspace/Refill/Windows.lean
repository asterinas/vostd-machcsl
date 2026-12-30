import M0.Runtime.Kspace.Refill
import M0.Runtime.Kspace.Pool.Exit.Spec

/-! Each code window is obtained from the checked ELF once. The split
reuses get_slot. Recursive transfers reuse the global search entry
and the same exhausted return as the first allocation. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early Format FrameAllocator Pool

set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

theorem reserved : Pool.reserve ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro i hi
  simp only [Console.reservedCode,Console.kspaceCode,List.mem_append,hi,or_true]

theorem tableRows : Console.tableCode ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro i hi
  simp only [Console.reservedCode,Console.kspaceCode,List.mem_append,hi,or_true,true_or]

private theorem lookupRows : code (Resolve.sites false false) ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro i hi
  simp only [Console.reservedCode,Console.insertionCode,PushChunk.More.rows,
    PushChunk.rows,Insert.rows,Insert.after,Early.code,List.map_append,List.mem_append] at hi ⊢
  grind only

theorem successRows : Success.rows ⊆ Console.program.rows := by
  refine List.Subset.trans (l₂ := Pool.reserve ++ Console.refillCode ++ code (Resolve.sites false false))
    ?_ (List.append_subset.mpr ⟨List.append_subset.mpr ⟨reserved,rows⟩,lookupRows⟩)
  intro i hi
  simp only [Success.rows,Success.exactRows,Success.returnRows,Pool.Split.rows,
    Pool.Split.roundRows,Pool.Split.lookupRows,Pool.reserve,Pool.successExtra,Pool.splitExtra,
    Console.refillCode,Pool.Choose.rows,Pool.Choose.emptyRows,GlobalReturn.rows,
    GlobalReturn.sites,GlobalReturn.tag,ite_true,Bool.false_eq_true,ite_false,
    Early.code,List.map_append,List.mem_append] at hi ⊢
  grind only

theorem balanceRows : Balance.rows ⊆ Console.program.rows := by
  intro i hi
  exact reserved (by simp only [Pool.reserve,List.mem_append,hi,or_true,true_or])

theorem exitRows : Pool.Exit.rows ⊆ Console.program.rows := by
  intro i hi
  exact reserved (by
    simp only [Pool.Exit.rows,Pool.reserve,List.mem_append] at hi ⊢
    grind only)

theorem cacheRows : Cache.Complete.rows ⊆ Console.program.rows := by
  have current : Current.rows ⊆ Console.program.rows := by
    rw [Console.program,Replay.Program.rows_reserve]
    intro i hi
    simp only [Console.reservedCode,Console.allocatorCode,Console.accountCode,FrameAllocator.Add.rows,
      List.mem_append,hi,or_true,true_or]
  refine List.Subset.trans (l₂ := Pool.reserve ++ Current.rows) ?_
    (List.append_subset.mpr ⟨reserved,current⟩)
  intro i hi
  simp only [Cache.Complete.rows,Pool.reserve,Cache.Complete.extra,Cache.Debit.rows,
    Cache.Debit.before,Cache.Debit.extra,List.mem_append] at hi ⊢
  grind only

theorem transferRows : Transfer.Pools.rows ⊆ Console.program.rows := by
  have failure : code Resolve.error ⊆ Console.program.rows := by
    rw [Console.program,Replay.Program.rows_reserve]
    intro i hi
    simp only [Console.reservedCode,Console.insertionCode,PushChunk.More.rows,PushChunk.rows,
      Probe.rows,Early.code,List.map_append,List.mem_append] at hi ⊢
    grind only
  refine List.Subset.trans
    (l₂ := (Pool.reserve ++ Console.refillCode) ++ Success.rows ++ code Resolve.error) ?_
    (List.append_subset.mpr ⟨List.append_subset.mpr
      ⟨List.append_subset.mpr ⟨reserved,rows⟩,successRows⟩,failure⟩)
  intro i hi
  simp only [Transfer.Pools.rows,Transfer.Global.rows,Transfer.Global.selectSites,
    Transfer.Global.push,Transfer.Global.inspect,Transfer.Global.bodyRows,Transfer.Global.finishRows,
    Console.refillCode,Fallback.rows,GlobalCall.rows,GlobalCall.sites,GlobalSearch.rows,
    Pool.Choose.rows,Pool.Choose.emptyRows,Success.rows,Success.exactRows,Success.returnRows,
    GlobalReturn.allRows,GlobalReturn.allSites,GlobalReturn.rows,GlobalReturn.sites,
    GlobalReturn.tag,ite_true,Bool.false_eq_true,ite_false,Pool.reserve,Early.code,List.map_append,
    List.mem_append] at hi ⊢
  grind only

private theorem over : Transfer.over ⊆ GlobalSearch.sites := by
  have prefixEq : GlobalSearch.blocks.first = Transfer.over ++
      (rv_sites% KA.poolGlobalSnapshot [rv_pc% KA.globalAllocChunk [143],
        rv_pc% KA.globalAllocChunk [148]]) := by kernel_rfl
  intro i hi
  simp only [GlobalSearch.sites,Search.Code.sites,prefixEq,List.mem_append,hi,true_or]

theorem descentRows : Transfer.descentRows ⊆ Console.program.rows := by
  refine List.Subset.trans (l₂ := Transfer.Pools.rows) ?_ transferRows
  intro i hi
  have sub : code Transfer.over ⊆ code GlobalSearch.sites := List.map_subset _ over
  have cut : i ∈ code Transfer.over → i ∈ code GlobalSearch.sites := fun h => sub h
  simp only [Transfer.descentRows,Transfer.descentSites,Transfer.rejectSites,Transfer.nextSites,
    Transfer.Pools.rows,Transfer.rows,Transfer.Global.rows,Transfer.Global.selectSites,
    Transfer.Global.push,Transfer.Global.inspect,GlobalReturn.sites,GlobalReturn.tag,
    Bool.false_eq_true,ite_false,GlobalReturn.allRows,GlobalReturn.allSites,
    Early.code,List.map_append,List.mem_append] at hi cut ⊢
  grind only

end M0.Runtime.Kspace.Refill
