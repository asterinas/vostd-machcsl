import M0.Runtime.Kspace.Table.Replenish.LockedStock

/-! Recover the acquired block and the two surviving free lists on
the global path when balance requests no transfer. The spill frame,
all fields of the parent table and the preemption count are retained. -/
namespace M0.Runtime.Kspace.Table.Replenish.Locked
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open Pool Pool.Transfer
open Pool.Transfer.Pools (View)
open Cache.Refill (poolSP)
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {img : Image} {b : BootConfig} {s t u v w : State} {root old : PAddr}
    {d : Nat} {y : View} {r q : RegMap}

theorem preserved {page : PAddr} (p : Plan b) (parent : Slot.Frame b page)
    (away : Reserve.Away y page) (room : AllocEntry.Room d)
    (h : Prior img b s t root d old y r q) (f : Fallback b t w d y q)
    (step : Balanced w v y d b.harts) (drop : Released v u y) :
    AllocEntry.Success.Preserved b page d t.mem u.mem := by
  have mem := memory h f
  have shape : Shape t.mem v.mem := by rw [step.mem]; exact mem.shape
  refine ⟨shape.trans drop.shape,?_⟩
  intro a k x word held
  rcases held with ⟨lo,hi⟩ | ⟨lo,hi⟩ | ⟨rfl,rfl⟩
  · have first := h.input.ready.room.bound.2.1
    have last := h.input.ready.room.endAt
    have base := room.base
    have stack := mem.stack word (by omega) hi
    rw [← step.mem] at stack
    exact drop.keep stack (.inr (Nat.le_trans hi (by decide +kernel)))
      (.inr (Nat.le_trans hi (by decide +kernel)))
  · obtain ⟨x,z,guard,_,post,call⟩ := f.trace
    have before := guard.descriptor p h.input.ready.room parent word lo
    have out : ¬ Success.Covered y.g page.toNat := fun glob => away (.inl glob)
    have kept := post.outside parent out before lo hi
    rw [← call.mem,← step.mem] at kept
    have high := Nat.le_trans (parent.afterDataAt p 0 (by decide)) lo
    exact drop.keep kept (.inl (Nat.le_trans (by decide +kernel) high))
      (.inl (Nat.le_trans (by decide +kernel) high))
  exact drop.keep (by rw [step.mem]; exact mem.keep word)

theorem constants (h : Prior img b s t root d old y r q) (f : Fallback b t w d y q)
    (step : Balanced w v y d b.harts) (drop : Released v u y) : ReadOnly img u.mem := by
  intro a k inside
  obtain ⟨lo,hi⟩ := Boot.constantRange inside
  have gap {addr n} (ok : apart addr n initRoPA initRoSize := by decide +kernel) :
      apart addr n a k := by
    unfold apart at *
    omega
  have ext : Global.Shared a k := ⟨Nat.le_trans (by decide +kernel) lo,gap,gap,Nat.le_trans hi (by decide +kernel)⟩
  have ro := (memory h f).keep (h.post.held.ro inside) ext gap
  rw [← step.mem] at ro
  exact drop.keep ro gap gap

theorem collect (p : Plan b) (room : AllocEntry.Room d)
    (h : Prior img b s t root d old y r q) (f : Fallback b t w d y q)
    (stay : (globalBalance y d b.harts).move = none) (exit : Outcome s w u r d old y b.harts)
    (hit : Serve.granted y.g 3) : Recovered img b t u (Serve.block y.g 3) d y (globalAfter y) := by
  rw [Outcome,stay] at exit
  change ∃ v, Balanced w v y d b.harts ∧ Released v u y ∧ Resume s u r d old y at exit
  obtain ⟨v,step,drop,_⟩ := exit
  have prev := assets p h f hit
  rw [← step.mem] at prev
  have kept := prev.release p drop
  have mem := memory h f
  refine ⟨fun fr away => preserved p fr away room h f step drop,constants h f step drop,kept.inside,kept.released,
    ⟨drop.keep (by rw [step.mem]; exact mem.keep h.post.held.bounds.beginAt),
      drop.keep (by rw [step.mem]; exact mem.keep h.post.held.bounds.endAt)⟩,
    drop.keep (by rw [step.mem]; exact mem.keep h.post.held.cpu),
    drop.keep (by rw [step.mem]; exact mem.keep h.cpus),?_,drop.unlocked,kept.stored,kept.glob,
    kept.loc,fun before => ledgerOfHit (by decide) hit kept.coverage before,
    fun inside => .inl (kept.coverage.inside inside)⟩
  change Word u.mem buddySizePA 8 (Serve.current y.g 3).amount
  rw [Serve.current_amount]
  exact drop.published

end M0.Runtime.Kspace.Table.Replenish.Locked
