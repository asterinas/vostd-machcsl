import M0.Runtime.FrameAllocator.Chunk.Continue

/-! The insertion occupies one frame descriptor and updates the list.
Its caller's frame remains untouched. The two following instructions
either restart the order calculation or select the unlock epilogue. -/
namespace M0.Runtime.FrameAllocator.Chunk
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 1450000

variable {b : BootConfig} {s t u : State} {r : RegMap} {lo bytes id total : PAddr}
    {first : Bool} {k : Nat}

theorem Saved.returned (old : Saved r s.mem) (push : PushChunk.Returned s t total) : Saved r t.mem :=
  ⟨push.saved old.saved,old.ra,old.stack,push.keep old.status,push.keep old.owner,
    push.shape.has old.size⟩

theorem Resumed.returned (h : Resumed s t lo bytes) (push : PushChunk.Returned u s total)
    (live : Saved r u.mem) (held : Report.Word u.mem (buddyPA+8) 4 1) :
    ReturnAdd.Ready r t total :=
  h.finish (live.returned push) (push.locked held) push.count

def revisit := Choose.rows ++ invokeRows

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} {img : Image} {v : State}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (bank : imageBank.Within machine.ram)
    (ok : Buddy.ImageOK img)

include hc bank ok

theorem revisitPath (resume : Resumed u v lo bytes) (more : rest lo bytes ≠ 0)
    (ro : ReadOnly img u.mem) (space : Walk.StackSpace u.mem)
    (held : Report.Word u.mem (buddyPA+8) 4 1) :
    ∃ x y, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Choose.entry
      (v.own cpu) revisit Insert.entry (y.own cpu) ∧ y.mem = u.mem ∧
      Invoked x y false (following lo bytes) (rest lo bytes) := by
  obtain ⟨x,route,choose⟩ := Choose.execute (resume.again more ok ro)
  have access := Tree.access cpu hc b rsw
  have pre := Route.path cpu hc bank access route
  have eq := choose.mem.trans resume.mem
  obtain ⟨y,path,call⟩ := invoke cpu hc bank access choose (resume.progress.more more)
    (by rw [eq]; exact space) (by rw [eq]; exact held)
  exact ⟨x,y,pre.append path,call.untouched.trans eq,call⟩

end M0.Runtime.FrameAllocator.Chunk
