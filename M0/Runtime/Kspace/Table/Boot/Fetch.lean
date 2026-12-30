import M0.Runtime.Kspace.Table.Boot.Link
import M0.Runtime.Kspace.Table.Boot.MappingCode
import M0.Runtime.Kspace.Table.Boot.Windows
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ChildLookup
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

theorem boundarySites : boundaryRows ⊆ Console.program.rows := by
  rw [Console.program,Replay.Program.rows_reserve]
  intro i hi
  simp only [Console.reservedCode,Console.kspaceCode,List.mem_append,hi,or_true,true_or]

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

theorem allSites : Linear.Fill.selectionRows ⊆ Console.program.rows := by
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
    simp only [Linear.nextRows,Linear.emptyRows,Linear.releaseRows,boundaryRows,exitRows,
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

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem fetch (img : Image) :
    M0.Mapped.windows img Console.program.rows ⊢@{IProp GF}
      M0.Mapped.windows img mappingRows ∗ M0.Mapped.windows img Linear.Fill.selectionRows := by
  iintro #Hw
  isplit
  · iapply Replay.Program.subsetWindows img (fun _ h => firstSites h) $$ Hw
  iapply Replay.Program.subsetWindows img (fun _ h => allSites h) $$ Hw

end M0.Runtime.Kspace.Table.Boot
