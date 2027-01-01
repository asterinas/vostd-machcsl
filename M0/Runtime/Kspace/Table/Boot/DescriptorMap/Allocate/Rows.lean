import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Inherit
import M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate.Transfer

/-! Every edge uses a previously certified instruction window. The
second allocation uses the same code addresses as the first. -/
namespace M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Linear
open Cursor.Child (arg refPtr)
open Report (Word)

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

variable {b : BootConfig} {s t u v w y z c : State} {a fresh word old limit source lo hi : PAddr}
    {img : Image} {x : BitVec 32} {i d : Nat} {xs : List PAddr}

open Cursor.Child.Advance

private theorem checkIncluded :
    checkRows ⊆ extra ++ Cursor.Find.rows ++ Cursor.Lock.suffixRows := by
  have split : Cursor.Find.locate = compare ++ locate := by kernel_rfl
  intro row hit
  simp only [checkRows,selectRows,liveRows,Cursor.Child.Advance.inspectRows,extra,Cursor.Find.rows,
    Cursor.Find.sites,Cursor.Find.descend,Cursor.Lock.suffixRows,Cursor.Lock.fieldRows,
    split,code,List.map_append,List.mem_append] at hit ⊢
  grind only

theorem transferIncluded : transferRows ⊆ finishRows := by
  intro row hit
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  rcases List.mem_append.mp hit with hit|hit
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hit))
  exact checkIncluded hit

private theorem saveIncluded :
    saveRows ⊆ Cursor.Child.takeRows ++ Cursor.Child.validateRows ++ Cursor.Child.dispatchRows := by
  intro row hit
  simp only [saveRows,Cursor.Child.validateRows,code,List.map_append,List.mem_append] at hit ⊢
  grind only

theorem inheritIncluded : inheritRows ⊆ finishRows := by
  intro row hit
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rcases List.mem_append.mp hit with hit|hit
  · exact List.mem_append_left _ (saveIncluded hit)
  exact List.mem_append_right _ hit

theorem allocateIncluded : rows ⊆ finishRows := fun _ hit => List.mem_append_right _ hit

end M0.Runtime.Kspace.Table.Boot.DescriptorMap.Allocate
