import M0.Runtime.Kspace.Table.Boot.Link
import M0.Runtime.Kspace.Table.Boot.MappingCode
import M0.Runtime.Kspace.Table.Boot.Windows
import M0.Runtime.Kspace.Table.Boot.KernelStart.Path
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Windows
import M0.Runtime.Kspace.Refill.Windows
import M0.Runtime.Format.MappingCode

/-! Reuse the same instruction windows on every trip through the
linear mapping loop, including the final size test and both exits. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Mapped Metadata.Borrow Format
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem additionalSize : additional.length = 189 ∧ DirectMap.Loop.rows.length = 33 := by
  decide +kernel

theorem encoderSites : Mapping.rows ⊆ Console.program.rows := by
  intro x hx
  apply Console.postRows
  simp only [Console.throughBorrow,List.mem_append,hx,true_or,or_true]

theorem repeatedSites : DirectMap.selectRows ++ Early.code DirectMap.invoke ⊆
    Console.program.rows := by
  intro x hx
  apply Refill.tableRows
  simp only [Console.tableCode,DirectMap.rows,List.mem_append] at hx ⊢
  grind only

theorem additionalSites : additional ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro i hi
  simp only [Console.reservedCode,Console.kspaceCode,List.mem_append,hi,or_true,true_or]

theorem firstSites : mappingRows ⊆ Console.program.rows := by
  intro x hx
  rcases List.mem_append.mp (mappingSites hx) with enc | fresh
  · exact encoderSites enc
  exact additionalSites (List.mem_append_left _ fresh)

theorem loopSites : DirectMap.Loop.rows ⊆ Console.program.rows := by
  intro x hx
  rcases List.mem_append.mp hx with test | old
  · exact additionalSites (List.mem_append_right _ test)
  exact repeatedSites old

theorem linearSites : Linear.rows ⊆ Console.program.rows := by
  intro x hx
  rcases List.mem_append.mp hx with check | install
  · simp only [Linear.inspectRows,List.mem_append] at check
    rcases check with ((h | h) | h) | h
    · exact loopSites h
    all_goals
      apply Refill.tableRows
      simp only [Console.tableCode,List.mem_append,h,or_true,true_or]
  apply firstSites
  simp only [mappingRows,forwardRows,replacedRows,publishRows,installRows,
    Install.rows,Install.finishRows,Install.returnRows,List.mem_append] at install ⊢
  grind only

theorem fullBoundarySites : boundaryRows ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro i hi
  simp only [Console.reservedCode,Console.kspaceCode,List.mem_append,hi,or_true,true_or]

theorem boundarySites : directBoundary ⊆ Console.program.rows :=
  List.Subset.trans (List.subset_append_left ..) fullBoundarySites

theorem attachSites : Linear.attachRows ⊆ Console.program.rows := by
  have subset : Linear.attachRows ⊆ Cached.code := by
    intro i hi
    simp only [Linear.attachRows,Linear.storeRows,Linear.claimRows,Cached.code,Cache.Request.rows,
      AllocEntry.Success.rows,AllocEntry.Success.suffixRows,List.mem_append] at hi ⊢
    grind only
  apply List.Subset.trans subset
  apply List.Subset.trans _ windows
  intro i hi
  simp only [rows,afterClaim,reloadRows,seriesRows,List.mem_append,hi,true_or,or_true]

theorem selectionSites : Linear.Fill.selectionRows ⊆ Console.program.rows := by
  intro x hx
  rcases List.mem_append.mp hx with reached | child
  case inr =>
    apply windows
    simp only [rows,afterClaim,reloadRows,followRows,directRows,Cursor.Approach.lockRows,
      Cursor.Approach.rows,List.mem_append,child,true_or,or_true]
  rcases List.mem_append.mp reached with fill | lookup
  case inr =>
    apply windows
    simp only [rows,afterClaim,reloadRows,followRows,directRows,Cursor.Approach.lockRows,
      Cursor.Approach.rows,List.mem_append,lookup,true_or,or_true]
  rcases List.mem_append.mp fill with earlier | recursive
  case inr =>
    exact boundarySites (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ recursive)))
  rcases List.mem_append.mp earlier with tail | cleanup
  case inr =>
    apply boundarySites
    simp only [Linear.nextRows,Linear.emptyRows,Linear.releaseRows,directBoundary,exitRows,
      List.mem_append] at cleanup ⊢
    grind only
  rcases List.mem_append.mp tail with partialRun | probe
  case inr =>
    exact boundarySites (List.mem_append_right _ (List.mem_append_right _ probe))
  rcases List.mem_append.mp partialRun with after | more
  case inr =>
    rcases List.mem_append.mp more with resume | loop
    · exact boundarySites (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ resume)))
    exact linearSites loop
  simp only [Linear.cacheRows,Linear.allocateRows,Linear.requestRows,List.mem_append] at after
  have site (member : x ∈ AllocEntry.rows) : x ∈ Console.program.rows := by
    apply Refill.tableRows
    simp only [Console.tableCode,List.mem_append,member,true_or,or_true]
  rcases after with ((((down | entry) | alloc) | dispatch) | cache) | attached
  · exact boundarySites (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ down)))
  · exact boundarySites (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ entry)))
  · have used : x ∈ AllocEntry.rows := by
      simp only [AllocEntry.rows,AllocEntry.startRows,AllocEntry.decisionRows,Early.code,
        List.map_append,List.mem_append] at alloc ⊢
      grind only
    exact site used
  · apply site
    simp only [AllocEntry.rows,AllocEntry.startRows,Early.code,List.map_append,
      List.mem_append] at dispatch ⊢
    grind only
  · exact requestWindows (List.mem_append_left _ cache)
  exact attachSites attached

theorem descriptorSites : descriptorRows ⊆ Console.program.rows :=
  List.Subset.trans (List.subset_append_right ..) fullBoundarySites

theorem childSites : Cursor.Child.rows ⊆ Console.program.rows := by
  have decision : AllocEntry.decisionRows ⊆ AllocEntry.rows := by
    intro x h
    simp only [AllocEntry.decisionRows,AllocEntry.rows,AllocEntry.startRows,Early.code,
      List.map_append,List.mem_append] at h ⊢
    grind only
  intro x h
  simp only [Cursor.Child.rows,Cursor.Child.takeRows,List.mem_append] at h
  rcases h with ((((take | lock) | validate) | dispatch) | branch)
  · apply descriptorSites
    simp only [descriptorRows,Cursor.Child.extra,List.mem_append,take,or_true,true_or]
  · apply windows
    simp only [rows,afterClaim,reloadRows,followRows,directRows,Cursor.Approach.lockRows,
      Cursor.Lock.rows,List.mem_append,lock,true_or,or_true]
  · apply descriptorSites
    simp only [descriptorRows,Cursor.Child.extra,List.mem_append,validate,or_true,true_or]
  · apply descriptorSites
    simp only [descriptorRows,Cursor.Child.extra,List.mem_append,dispatch,or_true,true_or]
  apply Refill.tableRows
  simp only [Console.tableCode,List.mem_append,decision branch,true_or,or_true]

theorem allocateSites : DescriptorMap.Allocate.rows ⊆ Console.program.rows := by
  intro x h
  simp only [DescriptorMap.Allocate.rows,DescriptorMap.Allocate.claimRows,
    DescriptorMap.Allocate.serveRows,List.mem_append] at h
  rcases h with (((alloc | cache) | encode) | last)
  · apply Refill.tableRows
    have site : x ∈ AllocEntry.rows := by
      simp only [AllocEntry.rows,AllocEntry.startRows,Early.code,List.map_append,List.mem_append]
      simp only [Early.code] at alloc
      grind only
    simp only [Console.tableCode,List.mem_append,site,true_or,or_true]
  · exact requestWindows cache
  · apply attachSites
    simp only [Linear.encodeRows,Linear.attachRows,Linear.storeRows,Linear.claimRows,
      List.mem_append] at encode ⊢
    grind only
  apply attachSites
  simp only [DescriptorMap.Allocate.publishRows,Linear.attachRows,Linear.storeRows,
    List.mem_append] at last ⊢
  grind only

theorem requestSites : DescriptorMap.rows ⊆ Console.program.rows := by
  have lock : Cursor.Lock.rows ⊆ Console.program.rows := by
    intro x hx
    apply windows
    simp only [rows,afterClaim,reloadRows,followRows,directRows,Cursor.Approach.lockRows,
      List.mem_append,hx,true_or,or_true]
  have dfs : Cursor.Dfs.Clear.rows ⊆ Console.program.rows := by
    intro x hx
    apply windows
    change x ∈ Cursor.Dfs.Root.recursive at hx
    simp only [rows,afterClaim,reloadRows,followRows,Cursor.Dfs.Root.rows,
      List.mem_append,hx,true_or,or_true]
  have pack : Cursor.New.publishRows ⊆ Console.program.rows := by
    intro x hx
    apply windows
    simp only [rows,afterClaim,reloadRows,followRows,Cursor.Approach.finishRows,
      List.mem_append,hx,true_or,or_true]
  have find : Cursor.Find.rows ⊆ Console.program.rows := by
    intro x hx
    apply selectionSites
    exact List.mem_append_right _ hx
  have suffix : Cursor.Lock.suffixRows ⊆ Console.program.rows :=
    List.Subset.trans (List.subset_append_right ..) lock
  simp only [DescriptorMap.rows,DescriptorMap.openRows,DescriptorMap.probeRows,
    DescriptorMap.acquireRows,DescriptorMap.publishRows,DescriptorMap.scanRows,
    DescriptorMap.Allocate.finishRows,DescriptorMap.firstRows,DescriptorMap.iteratorRows,
    DescriptorMap.copyRows,List.append_subset]
  repeat' constructor
  all_goals
    first
    | assumption
    | exact selectionSites
    | exact childSites
    | exact allocateSites
    | exact WordCopy.windows
    | intro x hx
      apply descriptorSites
      simp only [descriptorRows,Cursor.Child.extra,List.mem_append,hx,true_or,or_true]

theorem batchSites : DescriptorMap.completeRows ⊆ Console.program.rows := by
  intro x hx
  rcases List.mem_append.mp hx with request | installed
  · exact requestSites request
  rcases List.mem_append.mp (DescriptorMap.installedSites installed) with used | extra
  · exact selectionSites used
  rcases List.mem_append.mp extra with alloc | other
  · exact allocateSites alloc
  apply descriptorSites
  simp only [descriptorRows,descriptorTest,Largest.Next.rows,DirectMap.Loop.rowsAt,
    List.mem_append] at other ⊢
  grind only

theorem cleanupSites : DescriptorMap.Drop.cleanupRows ⊆ Console.program.rows := by
  intro x hx
  apply fullBoundarySites
  simp only [DescriptorMap.Drop.cleanupRows,DescriptorMap.Drop.rows,
    DirectMap.Release.Branch.program,List.mem_append] at hx
  simp only [boundaryRows,directBoundary,descriptorRows,DescriptorMap.Drop.extra,
    DirectMap.Drop.rows,List.mem_append]
  grind only

theorem descriptorProgram : DescriptorMap.program ⊆ Console.program.rows :=
  List.append_subset.mpr ⟨batchSites,cleanupSites⟩

theorem regionSites : KernelStart.program ⊆ Console.program.rows := by
  refine List.append_subset.mpr ⟨descriptorProgram,?_⟩
  intro site hit
  apply descriptorSites
  simp only [descriptorRows,KernelStart.extra,List.mem_append,hit,or_true,true_or]

theorem kernelSites : KernelMap.firstRows ⊆ Console.program.rows := by
  simp only [KernelMap.firstRows,KernelMap.copyRows,List.append_subset]
  repeat' constructor
  all_goals
    first
    | exact WordCopy.windows
    | intro site hit
      apply descriptorSites
      simp only [descriptorRows,KernelStart.extra,List.mem_append,hit,or_true,true_or]

theorem invokeSites : KernelStart.invokeRows ⊆ Console.program.rows :=
  List.append_subset.mpr ⟨regionSites,kernelSites⟩

theorem storeSites : KernelStart.storeRows ⊆ Console.program.rows := by
  intro i hit
  by_cases prior : i ∈ DescriptorMap.installedRows
  · exact batchSites (List.mem_append_right _ prior)
  apply descriptorSites
  simp only [KernelStart.storeRows,DescriptorMap.installedRows,Install.Series.rows,
    Install.Series.rowsAt,Install.Series.oneRowsAt,Install.Series.finishRowsAt,
    DirectMap.Loop.rowsAt,List.mem_append] at hit prior
  simp only [descriptorRows,KernelStart.extra,Largest.Next.rowsAt,
    Largest.Next.Site.mapper,List.mem_append]
  grind only

theorem unlockSites : KernelMap.unlockRows ⊆ Console.program.rows := by
  intro i hit
  apply fullBoundarySites
  simp only [KernelMap.unlockRows,List.mem_append] at hit
  simp only [boundaryRows,directBoundary,descriptorRows,KernelStart.extra,DirectMap.Drop.rows,
    List.mem_append]
  grind only

theorem restoreSites : Early.code KernelStart.restore ⊆ Console.program.rows := by
  intro i hit
  apply descriptorSites
  simp only [descriptorRows,KernelStart.extra,List.mem_append,hit,or_true,true_or]

theorem finishSites : KernelExit.finishRows ⊆ Console.program.rows := by
  refine List.append_subset.mpr ⟨?_,List.append_subset.mpr ⟨?_,?_⟩⟩
  · intro row hit
    apply descriptorSites
    simp only [descriptorRows,List.mem_append,hit,or_true,true_or]
  · exact fun _ hit => guardSites (List.mem_append_right _ hit)
  have sub : KernelExit.pop ⊆ KernelStart.restore := (List.take_sublist ..).subset
  exact (List.map_subset (fun i : Early.Site => (i.pc,i.row)) sub).trans restoreSites

theorem completeSites : KernelExit.completeRows ⊆ Console.program.rows := by
  refine List.append_subset.mpr ⟨finishSites,List.append_subset.mpr ⟨?_,?_⟩⟩
  · have same : KernelResume.ret = KernelStart.restore.drop 12 := by kernel_rfl
    rw [same]
    exact (List.map_subset (fun i : Early.Site => (i.pc,i.row))
      (List.drop_sublist ..).subset).trans restoreSites
  intro row hit
  apply descriptorSites
  simp only [descriptorRows,List.mem_append,hit,or_true,true_or]

theorem allSites : KernelStart.finalRows ⊆ Console.program.rows :=
  List.append_subset.mpr ⟨invokeSites,List.append_subset.mpr ⟨storeSites,
    List.append_subset.mpr ⟨unlockSites,completeSites⟩⟩⟩

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem fetch (img : Image) :
    M0.Mapped.windows img Console.program.rows ⊢@{IProp GF}
      M0.Mapped.windows img mappingRows ∗ M0.Mapped.windows img KernelStart.finalRows := by
  iintro #Hw
  isplit
  · iapply Replay.Program.subsetWindows img (fun _ h => firstSites h) $$ Hw
  iapply Replay.Program.subsetWindows img (fun _ h => allSites h) $$ Hw

end M0.Runtime.Kspace.Table.Boot
