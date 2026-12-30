import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ResumeSpec

/-! Recover the four cleared stack words and the descriptor bounds.
The length calculation uses the same saved endpoints as before the
recursive release. No frame-depth, endpoint or page-count premise
is introduced here. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear.Fill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t z w v y : State} {a word : PAddr}
    {img : Image} {r : FreeRAM}

open Report (Word)
open PadIntegral (Read)
variable {u : State} {x : BitVec 32} {m n : Memory} {child : PAddr}

theorem DroppedTail.empty (drop : DroppedTail b t u r a word)
    (ret : DirectMap.Release.Branch.Returned b u v (a+4096) cursorDepth) (p : Plan b) :
    DirectMap.Empty.Ready v cursorDepth := by
  refine ⟨(ret.regs 2 (by decide)).trans drop.args.stack,?_⟩
  intro i hi
  have read := drop.args.empty i hi
  refine ⟨read.1,ret.edits.keep p read.2 ?_ ?_⟩
  · rw [Drop.tagPosition cursorRoom hi]
    omega
  rw [Drop.tagPosition cursorRoom hi]
  have top : initStackPA.toNat + (cursorDepth + 96) + 8 ≤ Input.Tail.apPA.toNat := by decide +kernel
  omega

theorem DroppedTail.next (drop : DroppedTail b t u r a word)
    (ret : DirectMap.Release.Branch.Returned b u v (a+4096) cursorDepth) (p : Plan b)
    (test : DirectMap.Empty.Post v w) :
    DirectMap.Next.Ready w cursorDepth (FrameMeta.trackedStart b) ∧
      Track.Published (Track.region b) w.mem := by
  have stack := (test.keeps 2 (by decide)).trans ((ret.regs 2 (by decide)).trans drop.args.stack)
  have bounds : Track.Published (Track.region b) v.mem :=
    ⟨ret.edits.keep p drop.bounds.beginAt (by decide +kernel) (by decide +kernel),
      ret.edits.keep p drop.bounds.endAt (by decide +kernel) (by decide +kernel)⟩
  have space : Walk.StackSpace v.mem := fun ok => ret.edits.has (drop.args.space ok)
  rw [← test.mem] at bounds space
  exact ⟨⟨cursorRoom,stack,space,bounds.beginAt⟩,bounds⟩

theorem DroppedTail.resumed (drop : DroppedTail b t u r a word)
    (ret : DirectMap.Release.Branch.Returned b u v (a+4096) cursorDepth) (p : Plan b)
    (test : DirectMap.Empty.Post v w)
    (post : DirectMap.Next.Post w z cursorDepth (FrameMeta.trackedStart b)) :
    Resumed b t z a word := by
  have parent := preserveCount ret.edits p drop.parents.root drop.parents.rootCount
  have frame := drop.parents.parentHeld.frame
  have child := preserveCount ret.edits p frame drop.parents.parentCount
  have locked := ret.unlocked
  have isa := preserveISA ret.edits p drop.isa
  have empty := (drop.empty ret p).empty
  have bounds := (drop.next ret p test).2
  have slot : RootSlot w.mem a := by
    rw [test.mem]
    exact ret.edits.keep p drop.rootSlot (by decide +kernel) (by decide +kernel)
  rw [← test.mem] at locked parent child isa empty
  have size : DirectMap.Next.length w.regs = DirectMap.Next.length t.regs := by
    rw [DirectMap.Next.length,DirectMap.Next.length,test.keeps 18 (by decide),test.keeps 9 (by decide),
      ret.regs 18 (by decide),ret.regs 9 (by decide),drop.keeps 18 (by decide),drop.keeps 9 (by decide)]
  have gp := (test.keeps 3 (by decide)).trans (ret.gp.trans drop.gp)
  exact ⟨DescriptorCall.ofPost p drop.parents.root frame post slot gp isa locked parent child bounds empty size,
    v,w,test,post,size⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
