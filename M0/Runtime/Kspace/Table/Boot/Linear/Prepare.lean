import M0.Runtime.Kspace.Table.Boot.Linear.Descend
import M0.Runtime.Kspace.Table.DirectMap.Vacancy.Link
import M0.Runtime.Kspace.Table.AllocEntry.Proof

/-! Reconstruct the indirect entry passed by CursorMut::map. The
descriptor in the guard and the entry on the stack survive the callee
frame. The parent level and the PTE are read from these live resources. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {origin : Memory} {b : BootConfig} {s t : State} {a word : PAddr}

def callDepth := cursorDepth - 256
def entrySP := AllocEntry.top callDepth
def parentRef (b : BootConfig) := Check.guardVA b.limit cursorDepth + 8

theorem callRoom : AllocEntry.Room callDepth := by constructor <;> decide +kernel

def candidate (b : BootConfig) (a : PAddr) (s : State) :=
  AllocEntry.tested s callDepth (a+4096) 3 0 entrySP (parentRef b)

theorem Live.indirect (h : Live origin b s.mem a word (count b)) (p : Plan b)
    (small : Cursor.wide b.limit = false) (space : Walk.StackSpace s.mem)
    (post : Vacancy.Post s t entrySP (Check.guardVA b.limit cursorDepth) (count b) 0) :
    AllocEntry.Indirect b t (a+4096) callDepth entrySP (parentRef b) 0 3 ∧
    Live origin b (candidate b a t).mem a word (count b) := by
  have inter := h.belowCursor p post.writes (by decide +kernel)
  have edit := callRoom.writes t
  have last := inter.belowCursor p edit (by decide +kernel)
  have level := inter.held.level
  rw [Cursor.Lock.byteLevel,Cursor.level,small] at level
  refine ⟨⟨post.stack,post.arg,callRoom,fun hit => post.writes.has (space hit),
    inter.held.frame,level,⟨post.parent.1,edit.keep post.parent.2 (.inl ?_)⟩,?_,
    ⟨post.pte.1,edit.keep post.pte.2 (.inl ?_)⟩⟩,last⟩
  · exact Nat.le_of_eq callRoom.pastSpills
  · have ptr : parentRef b = Stack.addr cursorDepth + 48 +
        BitVec.ofNat 64 (16 * Cursor.New.Pack.selected b.limit + 8) := by
      rw [parentRef,Check.guardVA,Check.offset,BitVec.add_assoc,BitVec.ofNat_add]
      rfl
    rw [ptr]
    exact last.cursor.object.guard
  · exact Nat.le_trans (Nat.le_of_eq callRoom.pastSpills)
      (by rw [entrySP,callRoom.frame.first]; omega)

end M0.Runtime.Kspace.Table.Boot.Linear
