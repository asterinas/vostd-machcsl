import M0.Runtime.Kspace.Table.Boot.MappingCode
import M0.Runtime.Kspace.Table.Boot.Linear.Spec
import M0.Runtime.Kspace.Refill.Windows
import M0.Runtime.Format.MappingCode

/-! Reuse the same instruction windows on every trip through the
linear mapping loop, including the final size test. -/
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

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem fetch (img : Image) :
    M0.Mapped.windows img Console.program.rows ⊢@{IProp GF}
      M0.Mapped.windows img mappingRows ∗ M0.Mapped.windows img Linear.rows := by
  iintro #Hw
  isplit
  · iapply Replay.Program.subsetWindows img (fun _ h => firstSites h) $$ Hw
  iapply Replay.Program.subsetWindows img (fun _ h => linearSites h) $$ Hw

end M0.Runtime.Kspace.Table.Boot
