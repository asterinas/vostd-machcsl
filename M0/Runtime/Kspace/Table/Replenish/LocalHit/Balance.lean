import M0.Runtime.Kspace.Table.Replenish.LocalHit.Frame
import M0.Runtime.Kspace.Pool.Balance.Reacquire.Link
import M0.Runtime.Kspace.Pool.Balance.Unlocked.Link

/-! A local allocation never takes the global lock. Read the
published size and distinguish rebalancing from a direct return. -/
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

include h ready done call

theorem caller (p : Plan b) :
    Balance.Unlocked.Caller v (localBalance y d b.harts) := by
  have mem : v.mem = u.mem := call.mem
  have sp : (u.set 19 1).regs.get 2 = poolSP d :=
    (done.regs 2 (by decide)).trans h.callee.sp
  have held := done.stored.localAmount
  rw [LocalTake.result,Success.amount] at held
  refine ⟨⟨call.lists.trans ((done.regs 18 (by decide)).trans h.callee.localPool),
    call.guard.trans sp,?_,rfl,?_,?_,Refill.positive p,?_⟩,
    (call.keeps 2 (by decide)).trans sp,call.ra⟩
  · rw [mem]
    exact ⟨h.input.ready.room.tag.1,stampWord h ready done⟩
  · rw [mem]
    exact ⟨by decide +kernel,fixed ready done h.post.held.globalSize⟩
  · rw [mem]
    exact ⟨by decide +kernel,fixed ready done h.cpus⟩
  rw [mem]
  exact ⟨by dsimp only [localBalance]; decide +kernel,held⟩

theorem area : Balance.Reacquire.Area v.mem (localBalance y d b.harts) := by
  have room := h.input.ready.room
  have al := room.align
  have low := room.low
  have cap := room.upper
  obtain ⟨ptr,addr⟩ := Transfer.Slots.slot (d-192) (by omega) (by omega)
  have pos := room.tag.2.2
  have bound := (place room).2
  have below : initStackPA.toNat + initStackSize ≤ buddyLockPA.toNat := by decide +kernel
  rw [show v.mem = u.mem from call.mem]
  refine ⟨by dsimp only [localBalance]; decide +kernel,fixed ready done h.post.held.unlocked,
    ptr.1,room.tag.1,done.effect.has (h.space ptr.2),stampWord h ready done,?_,?_,?_⟩
  · exact .inl (show (physical (poolSP d)).toNat + 8 ≤ buddyLockPA.toNat by omega)
  · apply Or.inl
    change (stamp d).toNat + 1 ≤ buddyLockPA.toNat
    rw [poolSP,addr] at bound
    omega
  apply Or.inr
  change (physical (Stack.addr (d-192))).toNat + 8 ≤ (stamp d).toNat
  omega

end M0.Runtime.Kspace.Table.Replenish.LocalHit
