import M0.Runtime.Kspace.Table.Cursor.Live
import M0.Runtime.Kspace.Table.Cursor.Find.Boot

/-! Relate all decoded kernel-half entries to live, unlocked child
descriptors. The chosen cursor target is the root at level four or
its first kernel child at level three. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {img : Image} {b : BootConfig} {t : State} {r : FreeRAM}
    {a : PAddr} {x : BitVec 32}
    [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem Completed.rootNode (h : Completed img b t r a x) :
    owns (GF := GF) t.mem ⊢ ⌜Cursor.Node b t.mem a 4⌝ := by
  obtain ⟨_,_,_,closed,_⟩ := h
  exact closed.node

theorem Completed.childNode (h : Completed img b t r a x) (p : Plan b) (j : Fin 256) :
    owns (GF := GF) t.mem ⊢ ⌜Cursor.Node b t.mem (h.page.child j) 3⌝ := by
  have member := List.mem_reverse.mp (h.page.member j)
  obtain ⟨_,_,_,closed,_⟩ := h
  exact closed.archive.node p closed.level member

theorem Completed.firstNode (h : Completed img b t r a x) (p : Plan b) :
    owns (GF := GF) t.mem ⊢ ⌜Cursor.Node b t.mem (a+4096) 3⌝ := by
  have first := h.childNode (GF := GF) p 0
  have start : h.page.child 0 = a + 4096 := by
    apply neighbour _ h.page
    obtain ⟨_,_,_,_,installed,_⟩ := h
    exact installed
  rw [start] at first
  exact first

theorem Completed.chosenNode (h : Completed img b t r a x) (p : Plan b) :
    owns (GF := GF) t.mem ⊢ ⌜Cursor.Node b t.mem (Cursor.Find.chosen a b.limit (a+4096))
      ((Cursor.level b.limit).setWidth 8)⌝ := by
  unfold Cursor.Find.chosen Cursor.level
  split
  · exact h.rootNode
  exact h.firstNode p

end M0.Runtime.Kspace.Table.Boot
