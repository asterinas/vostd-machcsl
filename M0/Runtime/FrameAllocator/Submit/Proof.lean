import M0.Runtime.FrameAllocator.Submit.Handle
import M0.Runtime.FrameAllocator.Submit.Geometry
import M0.Runtime.FrameAllocator.Begin.Link

/-! Instantiate the table search and both splits from the actual
state left by allocator initialization. Every write is a scratch
store below the saved register slots. -/
namespace M0.Runtime.FrameAllocator.Submit
open MachCSL M0.Early M0.Regions.Normalize Metadata Metadata.Borrow Allocation Pools

set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

variable {b : BootConfig} {c : Cursors} {s t : State} {img : Image} {r : FreeRAM}

theorem run (p : Plan b) (supply : Captured.Supply b c r)
    (start : Begin.Post b c s t) (globals : Feed.Globals img t.mem) :
    ∃ q, Route sites entry t exitPC q ∧ Post b c img t q := by
  have inputs := start.inputs
  obtain ⟨_,_,ready,started⟩ := start.trace
  obtain ⟨v,route,search⟩ := Find.run (Find.ready ready started)
  rw [location b] at route
  have step := handle inputs route search (location b) (show 1 < 6 by decide)
  dsimp only at step
  rw [source_eq p] at step
  change ∃ q, Route sites entry t (Iterator.dest (Iterator.seek (outer b c) (inner b c) none)) q ∧
      Iterator.Post 6 1 (outer b c) (inner b c) (Iterator.seek (outer b c) (inner b c) none)
        t q at step
  obtain ⟨piece_eq,choose⟩ := chosen p supply
  rw [choose] at step
  obtain ⟨q,execution,post⟩ := step
  have args := post.args firstItem rfl
  have lo := args.loArg
  have hi := args.hiArg
  rw [piece_eq] at lo hi
  have read := globals.keep post.edit.broad
  have kept := post.edit.inputs inputs
  exact ⟨q,execution,⟨post.row.sp,post.row.traceLevel,lo,hi,kept.space,read.level⟩,
    start.frames.keep p post.edit.broad,read,kept,args,ordered p,post.edit,post.gp⟩

end M0.Runtime.FrameAllocator.Submit
