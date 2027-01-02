import M0.Runtime.Kspace.Table.Replenish.Spec
import M0.Runtime.Kspace.Cache.Refill.Memory
import M0.Runtime.Kspace.Pool.Select.Link

/-! The two borrows modify flags outside the pool headers. The
machine still sees the exact free lists and the counter values
certified before the miss. -/
namespace M0.Runtime.Kspace.Table.Replenish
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

structure Held (img : Image) (b : BootConfig) (m : Memory) (root old : PAddr) (y : View) : Prop where
  stored : Reserve.Stored b m y
  ledger : ∃ history, Refill.Ledger b y history
  away : Reserve.Away y root
  inventory : Pool.Success.Inventory b m y.g
  localInventory : Pool.Success.Inventory b m y.l
  globalSize : Word m buddySizePA 8 y.g.amount
  unlocked : Word m buddyLockPA 4 0
  cache : Word m Cache.Enter.borrowPA 8 (-1)
  pool : Word m Pool.borrowPA 8 (-1)
  empty : Word m Cache.Enter.countPA 8 0
  count : Word m Feed.counter 8 old
  cpu : Word m (KA.highPA KA.currentCpu) 4 0
  bounds : Track.Published (Track.region b) m
  ro : ReadOnly img m

theorem held (p : Plan b) (h : Input img b s root d old y) (post : Cache.Refill.Post s t d) :
    Held img b t.mem root old y := by
  have keep : Reserve.BorrowWrites s.mem t.mem := fun word lo =>
    post.keep h.ready word (Nat.le_trans (by decide +kernel) lo)
  have transfer {q k v} (word : Word s.mem q k v) (lo : initRoPA.toNat ≤ q.toNat := by decide +kernel)
      (cache : apart Cache.Enter.borrowPA 8 q k := by decide +kernel)
      (pool : apart Pool.borrowPA 8 q k := by decide +kernel) : Word t.mem q k v :=
    keep word lo cache pool
  have held := post.held h.ready
  obtain ⟨history,reserve⟩ := h.reserve
  refine ⟨Reserve.Stored.borrow reserve.stored p keep,⟨history,reserve.ledger⟩,reserve.separate,
    reserve.inventory.copy (fun f _ => keep.copy p f),
    reserve.localInventory.copy (fun f _ => keep.copy p f),
    transfer reserve.globalSize,transfer reserve.unlocked,held.1,held.2,transfer h.ready.empty,
    transfer h.pages.stock.count,transfer h.pages.stock.cpu,
    ⟨transfer h.pages.bounds.beginAt,transfer h.pages.bounds.endAt⟩,?_⟩
  intro q k inside
  obtain ⟨lo,hi⟩ := Boot.constantRange inside
  have gap {a} (ok : apart a 8 initRoPA initRoSize := by decide +kernel) : apart a 8 q k := by
    unfold apart at *
    omega
  exact keep (h.ro inside) lo gap gap

structure Post (img : Image) (b : BootConfig) (s t : State) (root : PAddr)
    (d : Nat) (old : PAddr) (y : View) : Prop where
  trace : ∃ u, Cache.Refill.Post s u d ∧ Pool.Select.Post b u t y.g y.l 3
  held : Held img b t.mem root old y

theorem Post.matched (h : Post img b s t root d old y) (ok : Pool.Select.selected y.l 3 < 18) :
    Pool.Select.Match b y.l 3 (Pool.Select.selected y.l 3) t := by
  obtain ⟨_,_,found⟩ := h.trace
  exact found.hit ok

end M0.Runtime.Kspace.Table.Replenish
