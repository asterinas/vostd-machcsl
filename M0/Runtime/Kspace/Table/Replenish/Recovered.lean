import M0.Runtime.Kspace.Table.Replenish.Schedule
import M0.Runtime.Kspace.Table.Cached.Refilled
import M0.Runtime.Kspace.Table.Reserve.Resume

/-! The common return invariant before the allocator gives the first
page to its caller and places the remaining seven pages in its cache.
No specific allocation history or allocation source is required. -/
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
open Pool
variable {r₀ q : RegMap}

def globalAfter (y : View) : View :=
  let g := Serve.current y.g 3
  ⟨g,Transfer.Global.sync g y.l,none⟩

def localAfter (y : View) := LocalTake.after y 3 (order y) (localBlock y)
def after (y : View) := if order y < 18 then localAfter y else globalAfter y

structure Recovered (img : Image) (b : BootConfig) (t u : State) (a : PAddr)
    (d : Nat) (y y' : View) : Prop where
  preserved : ∀ {page}, Slot.Frame b page → Reserve.Away y page →
    AllocEntry.Success.Preserved b page d t.mem u.mem
  ro : ReadOnly img u.mem
  inside : Split.Interior b u.mem a 3
  released : Insertion.Released b u.mem a
  bounds : Track.Published (Track.region b) u.mem
  cpu : Word u.mem (KA.highPA KA.currentCpu) 4 0
  cpus : Word u.mem (KA.highPA KA.numCpus) 4 (BitVec.ofNat 32 b.harts)
  size : Word u.mem buddySizePA 8 y'.g.amount
  lock : Word u.mem buddyLockPA 4 0
  stored : Reserve.Stored b u.mem y'
  glob : Success.Inventory b u.mem y'.g
  loc : Success.Inventory b u.mem y'.l
  ledger : ∀ {history}, Refill.Ledger b y history → Refill.Ledger b y' (history.take a 3)
  removed : ∀ {pos}, (Lists.Block.mk a 3).contains pos →
    Pool.Success.Covered y.g pos ∨ Pool.Success.Covered y.l pos

end M0.Runtime.Kspace.Table.Replenish
