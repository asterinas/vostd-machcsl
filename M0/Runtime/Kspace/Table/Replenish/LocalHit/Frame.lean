import M0.Runtime.Kspace.Table.Replenish.Schedule
import M0.Runtime.Kspace.Cache.Refill.Resume.Link

/-! Keep the two suspended caller frames across the dynamic split,
the callback, and the return from the local allocator. The lock flag
is untouched on this path. -/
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
theorem stack {addr : PAddr} {len : Nat} {value : BitVec (8*len)}
    (word : Word t.mem addr len value)
    (low : initStackPA.toNat + (d-192) ≤ addr.toNat)
    (high : addr.toNat + len ≤ initStackPA.toNat + initStackSize) :
    Word u.mem addr len value := by
  have depth := ready.enough
  have below := ready.below
  have split := (Transfer.Global.splitLayout (d-384) ready.aligned below).2
  have drop := (Transfer.Global.dropLayout (d-384) ready.aligned (by omega) depth).2
  have table := ready.detach.table.above
  have cap : initStackPA.toNat + initStackSize ≤ initRoPA.toNat := by decide +kernel
  have ids : initRoPA.toNat ≤ ListId.counter.toNat := by decide +kernel
  have top : initRoPA.toNat ≤ Input.Tail.apPA.toNat := by decide +kernel
  exact done.effect.keep word ⟨.inl (by omega),.inl (by omega),.inr (by omega),
    .inr (by omega),by omega⟩

include h ready done in
theorem stampWord : Word u.mem (stamp d) 1 2 := by
  have room := h.input.ready.room
  have off := room.tag.2.2
  have := room.upper
  have := room.low
  exact stack ready done h.saved.tag (by omega) (by omega)

include ready done in
theorem fixed {addr : PAddr} {len : Nat} {value : BitVec (8*len)} (word : Word t.mem addr len value)
    (gap : apart (physical Local.primary) (Insertion.bytes 18) addr len := by decide +kernel)
    (ok : initStackPA.toNat + initStackSize ≤ addr.toNat ∧ apart ListId.counter 8 addr len ∧
      addr.toNat+len ≤ Input.Tail.apPA.toNat := by decide +kernel) :
    Word u.mem addr len value :=
  done.effect.keep word (ready.outside gap ok)

include h ready done in
theorem suspended : Cache.Refill.Suspended s.regs r₀ d u.mem := by
  have room := h.input.ready.room
  have low := room.bound.1
  have off := room.tag.2.2
  exact h.saved.toSuspended.transfer room
    (fun word lo hi => stack ready done word (by omega) hi)
    (fixed ready done h.saved.held) (fixed ready done h.saved.cache)

end M0.Runtime.Kspace.Table.Replenish.LocalHit
