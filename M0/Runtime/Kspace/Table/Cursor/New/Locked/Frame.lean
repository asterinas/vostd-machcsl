import M0.Runtime.Kspace.Table.Cursor.New.Locked.Proof

/-! Send a fresh guard to the shared DFS contract and recover the
caller's full register save when it comes back. -/
namespace M0.Runtime.Kspace.Table.Cursor.New.Locked
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

open Iris
open PadIntegral (Read)

variable {b : BootConfig} {s t u v z : State} {a source lo hi : PAddr} {d : Nat}
    {g : Pack.Guard} {q : RegMap}

variable (h : Ready b s a d source lo hi g) (out : Sent b s t a d source lo hi g)
include h out

theorem ready : Dfs.Clear.Ready b t a (d-240) (g.level.setWidth 8) := by
  have := h.layout.room.aligned
  have := h.layout.room.upper
  have := h.depth
  have room : Dfs.Start.Room (d-240) := ⟨by omega,by omega,by omega⟩
  have off : (physical (sp d + 128)).toNat = initStackPA.toNat + (d-240+128) :=
    (h.layout.slot 128).2
  refine ⟨⟨room,out.stack,out.space,?_,?_,out.held.frame,out.held.level⟩,?_⟩
  · rw [out.ptr]; exact out.saved
  · rw [out.ptr,off]; omega
  rcases h.interval with leaf | ⟨depth,level,valid⟩
  · exact .inl leaf
  exact .inr ⟨⟨depth,base g lo,lo,hi⟩,level,out.beginAt,out.start,out.stop,valid⟩

theorem afterDfs (restored : Dfs.Restored t u (d-240))
    (saved : Callee.Frame.Saved sizeBytes (sp d) q s.mem) :
    Callee.Frame.Saved sizeBytes (sp d) q u.mem := by
  apply Pack.copySaved h.layout saved
  intro addr value word low high
  have off : (physical (sp d + 128)).toNat = initStackPA.toNat + (d-240+128) :=
    (h.layout.slot 128).2
  have := h.layout.room.upper
  exact restored.keep (out.writes.keep word (.inl (by omega))) (by omega) (by omega)

end M0.Runtime.Kspace.Table.Cursor.New.Locked
