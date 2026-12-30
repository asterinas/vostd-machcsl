import M0.Runtime.Kspace.Table.Boot.Completion
import M0.Runtime.Format.MappingCode

/-! Share the checked memset and preemption guard windows with
descriptor construction. Only the new callers and callees extend
the linked instruction footprint. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {tree : Tree.Model}
    {a sp : PAddr} {x : BitVec 32}
open Format Iris.BI Iris.ProofMode

theorem requestWindows : Cache.Request.rows ⊆ Console.program.rows := by
  have extra : Next.rows ++ (Cache.Enter.rows ++ Cache.Hit.extra) ⊆ Console.program.rows := by
    rw [Console.program,Replay.Program.rows_reserve]
    intro i hi
    simp only [Console.reservedCode,Console.kspaceCode,List.mem_append] at hi ⊢
    grind only
  refine List.Subset.trans (l₂ := (Next.rows ++ (Cache.Enter.rows ++ Cache.Hit.extra)) ++
    Cache.Complete.rows) ?_ (List.append_subset.mpr ⟨extra,Refill.cacheRows⟩)
  intro i hi
  simp only [Cache.Request.rows,Next.Request.rows,Next.rows,Next.before,Cache.Hit.rows,
    Cache.Hit.sites,Cache.Hit.claim,Cache.Hit.extra,Cache.Enter.rows,Cache.Enter.sites,
    Cache.Complete.rows,Cache.Batch.rows,Cache.Batch.sites,Early.code,List.map_append,
    List.mem_append] at hi ⊢
  grind only

open Pool in
private theorem localSupply : Replenish.localRows ⊆ Console.program.rows := by
  have current : Pool.rows ++ (Detach.Hart.rows ++ LocalTake.extra) ⊆ Console.program.rows := by
    rw [Console.program,Replay.Program.rows_reserve]
    intro i hi
    simp only [Console.reservedCode,Console.kspaceCode,List.mem_append] at hi ⊢
    grind only
  have tag : Miss.Return.empty =
      (rv_sites% KA.poolMissSnapshot [Miss.Return.entry,rv_pc% KA.localAllocChunk [160]]) ++
        LocalReturn.payload := by kernel_rfl
  refine List.Subset.trans (l₂ := _ ++ Success.rows) ?_
    (List.append_subset.mpr ⟨current,Refill.successRows⟩)
  intro i hi
  simp only [Replenish.localRows,LocalTake.rows,LocalTake.afterRows,LocalTake.exactRows,
    show Detach.Target.hart.rows = Detach.Hart.rows from rfl,LocalTake.extra,LocalTake.splitExtra,
    LocalTake.finishExtra,Divide.rows,Divide.roundRows,Divide.lookupRows,Finish.At.rows,
    LocalReturn.rows,LocalReturn.sites,LocalReturn.tag,ite_true,LocalReturn.extra,
    LocalBalance.rows,LocalBalance.extra,Pool.rows,Pool.sites,Miss.Return.sites,tag,
    Success.rows,Success.exactRows,Success.returnRows,Pool.Split.rows,Pool.Split.roundRows,
    Pool.Split.lookupRows,Pool.Finish.rows,BalanceCall.rows,Early.code,List.map_append,List.mem_append] at hi ⊢
  grind only

open Pool in
private theorem globalSupply : Replenish.globalRows ⊆ Console.program.rows := by
  have current : Pool.rows ⊆ Console.program.rows := by
    rw [Console.program,Replay.Program.rows_reserve]
    intro i hi
    simp only [Console.reservedCode,Console.kspaceCode,List.mem_append,hi,or_true,true_or]
  refine List.Subset.trans (l₂ := Pool.rows ++ Console.refillCode ++ Transfer.Global.rows) ?_
    (List.append_subset.mpr ⟨List.append_subset.mpr ⟨current,Refill.rows⟩,
      Transfer.Pools.globalRows.trans Refill.transferRows⟩)
  intro i hi
  simp only [Replenish.globalRows,Replenish.guardRows,LocalReturn.call,LocalReturn.sites,
    LocalReturn.tag,Bool.false_eq_true,ite_false,Pool.rows,Pool.sites,Miss.Return.sites,
    Console.refillCode,Pool.Fallback.rows,GlobalCall.rows,GlobalCall.sites,Pool.Choose.rows,
    Pool.Choose.emptyRows,Early.code,List.map_append,List.mem_append] at hi ⊢
  grind only

private theorem replenishment : Replenish.takeRows ⊆ Console.program.rows := by
  have stored : Next.rows ++ (Cache.Enter.rows ++ (Pool.rows ++
      Pool.Select.extra)) ⊆ Console.program.rows := by
    rw [Console.program,Replay.Program.rows_reserve]
    intro i hi
    simp only [Console.reservedCode,Console.kspaceCode,List.mem_append] at hi ⊢
    grind only
  refine List.append_subset.mpr ⟨List.Subset.trans ?_ stored,
    List.append_subset.mpr ⟨localSupply,globalSupply⟩⟩
  intro i hi
  simp only [Replenish.rows,Cache.Refill.rows,Pool.Select.footprint,
    Next.Request.rows,Next.rows,Next.before,Pool.rows,Pool.sites,Pool.Save.rows,
    Pool.Borrow.rows,Pool.Order.rows,Pool.Miss.Frame.rows,Pool.Miss.Search.rows,
    Early.code,List.map_append,List.mem_append] at hi ⊢
  grind only

open Pool Pool.Balance in
private theorem balancing : Replenish.balanceRows ⊆ Console.program.rows := by
  have extra : LocalBalance.extra ++ (Unlocked.extra ++ Reacquire.extra) ⊆ Console.program.rows := by
    rw [Console.program,Replay.Program.rows_reserve]
    intro i hi
    simp only [Console.reservedCode,Console.kspaceCode,LocalTake.extra,List.mem_append] at hi ⊢
    grind only
  have part : Balance.guard =
      (rv_sites% KA.poolBalanceSnapshot [Balance.guardPC,Unlocked.countStartPC]) ++ Unlocked.cpuCount := by
    kernel_rfl
  refine List.Subset.trans (l₂ := _ ++ (Balance.rows ++ Pool.Exit.rows)) ?_
    (List.append_subset.mpr ⟨extra,List.append_subset.mpr ⟨Refill.balanceRows,Refill.exitRows⟩⟩)
  intro i hi
  simp only [Replenish.balanceRows,Replenish.LocalHit.rows,Replenish.Locked.rows,Unlocked.returnRows,
    Unlocked.rows,Unlocked.towardRows,Unlocked.loadSites,Unlocked.afterSites,Unlocked.bypass,
    Unlocked.extra,LocalBalance.extra,Balance.rows,Balance.start,part,Balance.after,
    Pool.Exit.rows,Release.rows,Release.sites,Early.code,List.map_append,List.mem_append] at hi ⊢
  grind only

private theorem failure : AllocEntry.Failure.rows ⊆ Console.program.rows := by
  have part : AllocEntry.claim = AllocEntry.Failure.test ++
      (rv_sites% KA.tableAllocEntrySnapshot [rv_pc% KA.tableAllocEntry [32],AllocEntry.claimReturn]) := by
    kernel_rfl
  apply List.Subset.trans _ Refill.tableRows
  intro i hi
  simp only [Console.tableCode,AllocEntry.Failure.rows,AllocEntry.Failure.sites,AllocEntry.Failure.extra,
    AllocEntry.rows,part,Early.code,List.map_append,List.mem_append] at hi ⊢
  grind only

theorem responseWindows : Replenish.boundaryRows ⊆ Console.program.rows := by
  refine List.append_subset.mpr ⟨List.append_subset.mpr
    ⟨List.append_subset.mpr ⟨replenishment,balancing⟩,?_⟩,failure⟩
  refine List.append_subset.mpr ⟨?_,Refill.cacheRows⟩
  exact List.Subset.trans (List.subset_append_right ..) Refill.exitRows

end M0.Runtime.Kspace.Table.Boot
