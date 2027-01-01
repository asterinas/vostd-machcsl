import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Move
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Proof

/-! Slot tests, allocation, insertion and return reuse the instruction
windows of the linear mapper. A pop is the only new move_forward arm. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Linear Linear.Fill
open Report (Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w z : State} {a word child : PAddr}
    {img : Image} {r : FreeRAM} {x y : BitVec 32} {real : BootImage} {i d : Nat}

open Cursor.New
variable {g : Pack.Guard} {inv : Cached.Inventory}

open DirectMap
open Cursor.Dfs.Start (Depth)
variable {parent : PAddr} {l : Depth} {page : Page}

theorem continued : continuedRows ⊆ selectionRows := by
  intro site hit
  simp only [selectionRows,lookupRows,completeRows,Linear.allRows,List.mem_append,hit,true_or]

theorem prepareSites : prepareRows ⊆ continuedRows ++ Allocate.rows := by
  intro site hit
  have entered : DirectMap.Enter.rows ⊆ continuedRows := by
    apply List.Subset.trans _ Fill.included
    intro x hx
    simp only [stepRows,callRows,List.mem_append,hx,true_or]
  rcases List.mem_append.mp hit with call|rest
  · exact List.mem_append_left _ (entered call)
  simp only [Walk.belowRows,Walk.searchRows,Descend.rows,Descend.onceRows,Attach.rows,
    continuedRows,partialRows,cacheRows,allocateRows,requestRows,Down.splitRows,
    List.mem_append] at rest ⊢
  grind only

theorem writeSites : Install.Leaf.rows ++ Linear.exitRows ⊆ continuedRows := by
  apply List.Subset.trans _ Fill.included
  intro site hit
  simp only [stepRows,callRows,Install.Leaf.rows,Install.Leaf.lookupRows,moveRows,
    List.mem_append] at hit ⊢
  grind only

theorem shiftSites : Forward.Boundary.rows ⊆ continuedRows ++ Forward.Boundary.extra := by
  intro site hit
  have sub : Forward.Boundary.rows ⊆ Forward.insideRows ++ Forward.Boundary.extra := by
    intro x hx
    simp only [Forward.Boundary.rows,Forward.insideRows,Forward.Boundary.extra,Early.code,
      List.map_append,List.mem_append] at hx ⊢
    grind only
  rcases List.mem_append.mp (sub hit) with old|extra
  · apply List.mem_append_left
    apply moveIncluded
    exact List.mem_append_left _ (List.mem_append_right _ old)
  exact List.mem_append_right _ extra

theorem installedSites : installedRows ⊆ selectionRows ++ (Allocate.rows ++
    (Forward.Boundary.extra ++ DirectMap.Loop.rowsAt .descriptors)) := by
  intro site hit
  have linear (old : site ∈ continuedRows) : site ∈ selectionRows ++ (Allocate.rows ++
      (Forward.Boundary.extra ++ DirectMap.Loop.rowsAt .descriptors)) :=
    List.mem_append_left _ (continued old)
  have before (start : site ∈ prepareRows) : site ∈ selectionRows ++ (Allocate.rows ++
      (Forward.Boundary.extra ++ DirectMap.Loop.rowsAt .descriptors)) := by
    rcases List.mem_append.mp (prepareSites start) with old|alloc
    · exact linear old
    exact List.mem_append_right _ (List.mem_append_left _ alloc)
  simp only [installedRows,Install.Series.rows,Install.Series.rowsAt,
    Install.Series.oneRowsAt,Install.Series.finishRowsAt,List.mem_append] at hit
  rcases hit with init | start | write | ((ret | shift) | test)
  · exact before init
  · exact before (List.mem_append_left _ start)
  · exact linear (writeSites (List.mem_append_left _ write))
  · exact linear (writeSites (List.mem_append_right _ ret))
  · rcases List.mem_append.mp (shiftSites shift) with old|extra
    · exact linear old
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ extra))
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ test))

end M0.Runtime.Kspace.Table.Boot.DescriptorMap

