import M0.Runtime.Kspace.Table.Replenish.LocalHit.Link
import M0.Runtime.Kspace.Table.Replenish.Recovered

/-! The split shortens one local free list and distributes the extra
halves. The caller's root page is outside the entire selected interval,
so its child count, lock and metadata all survive the allocation. -/
namespace M0.Runtime.Kspace.Table.Replenish.LocalHit
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r : FreeRAM} {xs : List PAddr}
    {a z old : PAddr} {x : BitVec 32} {m n : Memory} {d : Nat}
open Iris.BI Iris.ProofMode
variable {root : PAddr} {real : BootImage} {l : BitVec 8} {used : List PAddr} {i : Nat}
open Pool.Transfer.Pools (View)
variable {y : View} {f : Bytes} {regs : RegMap} {cnt : BitVec 16}
open Pool
variable {r₀ q : RegMap}
open Cache.Refill (poolSP stamp)
variable {key : BitVec 32} {j : Nat}
    (h : Prior img b s t root d old y r₀ q)
    (ready : LocalTake.Ready b t q (d-384) 3 (order y) a xs Local.primary y.g y.l)
    (done : LocalTake.Post b t u q (d-384) 3 (order y) a Local.primary y.g y.l)
    (call : BalanceCall.Post (u.set 19 1) v)

include ready done in
theorem preserve {page : PAddr} (parent : Slot.Frame b page) (away : Reserve.Away y page)
    (room : AllocEntry.Room d) :
    AllocEntry.Success.Preserved b page d t.mem u.mem := by
  refine ⟨done.effect.toShape,?_⟩
  intro addr len val word live
  rcases live with ⟨lo,hi⟩ | ⟨lo,hi⟩ | ⟨rfl,rfl⟩
  · rw [room.base] at lo
    exact stack ready done word (by omega) hi
  · exact done.outside parent (fun hit => away (.inr hit)) word lo hi
  exact fixed ready done word

include h ready done in
theorem readonly : ReadOnly img u.mem := by
  intro addr len inside
  obtain ⟨lo,hi⟩ := Boot.constantRange inside
  have gap {z n} (ok : apart z n initRoPA initRoSize := by decide +kernel) :
      apart z n addr len := by
    unfold apart at *
    omega
  exact fixed ready done (h.post.held.ro inside) gap
    ⟨Nat.le_trans (by decide +kernel) lo,gap,Nat.le_trans hi (by decide +kernel)⟩

theorem collect (room : AllocEntry.Room d)
    (h : Prior img b s t root d old y r₀ q) (f : Taken b t v d y q)
    (stay : (localBalance y d b.harts).move = none)
    (exit : Result b s v w d old y r₀) :
    Recovered img b t w (localBlock y) d y (localAfter y) := by
  obtain ⟨a,xs,u,ready,done,call⟩ := f
  have got : localBlock y = a := by rw [localBlock,ready.head]; rfl
  have mem : w.mem = u.mem := (exit.stay stay).1.mem.trans call.mem
  obtain ⟨_,ledger⟩ := h.post.held.ledger
  have change := done.accounted ready ledger h.post.held.inventory h.post.held.localInventory
  unfold localAfter
  rw [got]
  constructor
  all_goals try rw [mem]
  · exact fun fr away => preserve ready done fr away room
  · exact readonly h ready done
  · exact done.interior
  · exact done.released ready
  · exact ready.trackAfter done.effect
  · exact fixed ready done h.post.held.cpu
  · exact fixed ready done h.cpus
  · exact fixed ready done h.post.held.globalSize
  · exact fixed ready done h.post.held.unlocked
  · exact done.stored
  · exact change.inventory
  · exact change.localInventory
  · exact fun old => change.toChange.ledger old
  exact fun {_} inside => .inr (change.coverage.inside inside)

end M0.Runtime.Kspace.Table.Replenish.LocalHit
