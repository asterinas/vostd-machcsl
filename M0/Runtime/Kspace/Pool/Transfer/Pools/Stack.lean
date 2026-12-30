import M0.Runtime.Kspace.Pool.Transfer.Pools.State

/-! Edits below the incoming stack pointer are permitted uniformly
across both callbacks and all recursive invocations. -/
namespace M0.Runtime.Kspace.Pool.Transfer.Pools
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator
open FrameAllocator.Lists (Model)
open Report (Word)

set_option maxHeartbeats 1500000

variable {b : BootConfig} {m n before : Memory} {g : Model} {x : View} {p : Pending}
    {s : State} {d k : Nat}

theorem Queue.stack (q : Queue b m p) (plan : Plan b)
    (edit : Writes m n initStackPA initStackSize) : Queue b n p :=
  ⟨q.count,q.long,q.frame,q.align,q.endAt,
    q.head.keep edit.toShape (Lists.Copy.via plan q.frame edit),
    fun frame lo hi => Lists.Copy.cell (Lists.Copy.via plan frame edit) (q.rest frame lo hi)⟩

theorem Live.stack (old : Live b g before x m) (plan : Plan b)
    (edit : Writes m n initStackPA initStackSize) : Live b g before x n := by
  refine ⟨Global.stackPair plan Local.table old.stored edit,
    ⟨Global.early edit old.pub.beginAt,Global.early edit old.pub.endAt⟩,
    ⟨Global.early edit old.dispatch.destructor,Global.early edit old.dispatch.callback⟩,
    old.inventory.copy (fun f _ => Lists.Copy.via plan f edit),
    old.localInventory.copy (fun f _ => Lists.Copy.via plan f edit),old.unique,
    fun eq => (old.pending eq).stack plan edit,old.partition,
    fun w ok => Global.early edit (old.keep w ok) ok.1,?_⟩
  intro a frame outside j v word hj
  exact Lists.Copy.via plan frame edit (by decide +kernel) (old.copy frame outside word hj) hj

def heap (plan : Plan b) (g : Model) (before : Memory) : Heap where
  holds := Live b g before
  stack live edit := live.stack plan edit

theorem Ready.live (h : Ready b g s d k) : Live b g s.mem (initial g) s.mem :=
  ⟨Local.initial h.stored h.empty,h.pub,h.dispatch,h.inventory,(fun _ _ _ h => by cases h),h.unique,
    (fun eq => nomatch eq),Partition.initial g,
    fun w _ => w,by intro a _ _ j v w hj; exact w⟩

theorem Ready.caller (h : Ready b g s d k) (plan : Plan b) :
    Caller.Ready (model (heap plan g s.mem)) (initial g) d k s :=
  ⟨h.toArgs,h.small,h.room,h.space,h.live⟩

end M0.Runtime.Kspace.Pool.Transfer.Pools
