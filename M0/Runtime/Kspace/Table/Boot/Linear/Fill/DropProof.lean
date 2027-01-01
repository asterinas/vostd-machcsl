import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropSpec

/-! The linear tail holds a level-three guard. Conversion to the
common drop contract imposes no restriction on either child tag. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open LeanRV64D MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

namespace Destructor
open DirectMap.Drop
open PadIntegral (Read)
open Report (Word)

variable {m n : Memory} {root limit : PAddr} {i : Nat}

theorem Ready.toAt (h : Ready s root limit) :
    Drop.ReadyAt s d root (Cursor.New.Pack.directGuard limit) (direct 0) (direct limit) := by
  have index : (Cursor.New.Pack.directGuard limit).index = 2 := h.view.toUpper.selected
  refine ⟨cursorRoom,by decide +kernel,h.space,h.stack,?_,?_,?_,?_,
    h.view.beginAt,h.view.stop,h.view.current⟩
  · rw [index]; exact h.view.active
  · rw [index]; exact h.view.descriptor
  · rw [index]; exact h.view.lower
  intro i lo hi
  rw [show i = 3 by omega]
  exact h.view.fourth

theorem Post.ofAt
    (out : Drop.PostAt s t d root (Cursor.New.Pack.directGuard limit) (direct 0) (direct limit)
      Drop.returnPC) : Post s t root limit := by
  obtain ⟨_,spill,tags⟩ := out.edits
  exact ⟨out.args,out.keeps,out.writes,fun slot => (slot.after spill).after tags⟩

end Destructor
end M0.Runtime.Kspace.Table.Boot.Linear.Fill
