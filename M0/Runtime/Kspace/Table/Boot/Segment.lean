import M0.Runtime.Kspace.Table.Boot.Foreground
import M0.Runtime.Kspace.Table.Boot.OriginISA

/-! The allocator restores the physical descriptor segment in s0/s1.
The logger moves it to s1/s2 and the root builder spills both words.
Recover their values even when the refill contract hides its caller. -/
namespace M0.Runtime.Kspace.Table.Boot
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {b : BootConfig} {s t u v w : State} {img : Image} {r : FreeRAM} {tree : Tree.Model}

def SegmentRegs (b : BootConfig) (regs : RegMap) :=
  regs.get 9 = (Scan.metadata b).lo ∧ regs.get 18 = (Scan.metadata b).hi

def CapturedSegment (b : BootConfig) (s : State) :=
  ∀ q, Refill.Frames q s.mem → SegmentRegs b q

theorem captureSegment (p : Plan b) (all : Input.mappedAll b)
    (ordinary : ¬ Refill.recursive b) (history : Input.allocatorPost img b s u r tree)
    (prior : Refill.Complete img b u t) : CapturedSegment b t := by
  obtain ⟨_,_,path⟩ := history
  rw [ite_eq_left all] at path
  obtain ⟨_,_,_,_,_,used,init,_,log,charge,complete,_⟩ := path
  have state := charge.classified p (log.classified p init.frames)
  have result := Drain.result p used.supply all.1 complete state
  have lo : u.regs.get 8 = (Scan.metadata b).lo :=
    (result.returned 8 (by decide)).trans (used.returned p).lo
  have hi : u.regs.get 9 = (Scan.metadata b).hi :=
    (result.returned 9 (by decide)).trans (used.returned p).hi
  obtain ⟨m,invoked,post⟩ := prior
  obtain ⟨_,_,_,issue,bal,progress⟩ := invoked.trace
  obtain ⟨q,frames,left,right⟩ := issue.saved bal
  rw [Refill.Progress,ite_eq_right ordinary] at progress
  subst m
  rw [Refill.Outcome,ite_eq_right ordinary] at post
  obtain ⟨_,_,returned,_,dispatch⟩ := post
  obtain ⟨y,_,other,move,delivery⟩ := returned.trace
  have after : Refill.Frames q y.mem := by
    unfold Refill.Settlement at move
    split at move
    · exact frames.transfer move.effect
    rw [move.1]
    exact frames
  have same := delivery.client.frames.agree after
  intro caller spill
  rw [dispatch.mem] at spill
  have restore := spill.agree delivery.frames
  exact ⟨restore.1.trans (same.1.trans (left.trans lo)),
    restore.2.trans (same.2.trans (right.trans hi))⟩

end M0.Runtime.Kspace.Table.Boot
