import M0.Runtime.Kspace.Table.Boot.Linear.Fill.DropSpec
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.Result

/-! Recover the lock level and the original range for all three
forms of a nonempty suffix. No assumption about an unused payload
is needed. -/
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

open Destructor (Upper View d)
open Drop (tag)

theorem topView {pa : PAddr} (h : TailCursor b m r a pa) :
    Upper m (a+4096) b.limit := by
  have parent := h.parent
  have current := h.fields.current
  have level : Cursor.Lock.byteLevel b.limit = Cursor.Dfs.Start.Depth.third.level := by
    rw [Cursor.Lock.byteLevel,Cursor.level,h.small]
    rfl
  refine ⟨h.small,parent.active,parent.descriptor,?_,h.origin,h.fields.stop,by rw [level]; exact current⟩
  obtain ⟨_,obj,copy⟩ := h.source
  have fourth := obj.tag 3 (by decide)
  rw [Cursor.New.Pack.active,Cursor.New.Pack.selected,h.small] at fourth
  exact copy fourth (TailGuards.originalHigh (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem plainView {pa : PAddr} (h : TailCursor b m r a pa) :
    View m (a+4096) b.limit := by
  refine ⟨topView h,?_⟩
  intro i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · by_cases long : 2^21 ≤ b.limit.toNat % 2^30
    · exact ⟨0,(h.vacant long).1⟩
    exact ⟨1,(h.lower long).active⟩
  exact ⟨1,h.second.active⟩

theorem ResumedChild.view (h : ResumedChild img b s y r a word) :
    View y.mem (a+4096) b.limit := by
  obtain ⟨_,_,_,pub,step,check,call⟩ := h.trace
  obtain ⟨_,level,guard⟩ := step.writes
  have old := pub.cursor
  have second := old.second.active
  rw [call.mem.trans check.mem]
  refine ⟨(topView old).copy ?_,?_⟩
  · intro q k val before lo ok
    exact guard.keep (level.keep before ok.2) (.inl (Nat.le_trans (by decide +kernel) lo))
  intro i hi
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · exact ⟨1,step.active⟩
  exact ⟨1,second.1,guard.keep (level.keep second.2 (by decide +kernel)) (by decide +kernel)⟩

theorem View.transfer (h : View m child b.limit)
    (keep : TailGuards.Preserved m n) : View n child b.limit := by
  refine ⟨h.toUpper.copy (fun old _ ok => keep old ok.1),?_⟩
  intro i hi
  obtain ⟨v,old⟩ := h.lower i hi
  refine ⟨v,old.1,keep old.2 ?_⟩
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> decide +kernel

theorem Exit.ready (h : Exit img b t r a word) : Destructor.Ready t (a+4096) b.limit := by
  obtain ⟨z,live,out⟩ := h.trace
  split at out
  · subst t
    exact ⟨live.frame,plainView live.cursor⟩
  obtain ⟨_,resume,done⟩ := out.ready
  exact ⟨done.frame,View.transfer (resume.view) done.keeps.cursor⟩

end M0.Runtime.Kspace.Table.Boot.Linear.Fill
