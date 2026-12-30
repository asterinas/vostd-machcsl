import M0.Runtime.Kspace.Table.Reserve.Link
import M0.Runtime.Kspace.Table.Loop.Complete
import M0.Runtime.Kspace.Cache.Refill.Link

/-! A caller can request another batch at any root slot. The local
cache must be empty. Its borrow and the local pool borrow must both
be available before entering the allocator. -/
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

structure Input (img : Image) (b : BootConfig) (s : State) (root : PAddr) (d : Nat)
    (old : PAddr) (y : View) : Prop where
  ready : Cache.Refill.Ready s d
  reserve : ∃ history, Reserve b s.mem root y history
  pages : Pages b s.mem [] old
  ro : ReadOnly img s.mem

theorem prepare {history : Refill.History} (p : Plan b) (depth : 384 ≤ d)
    (iter : Loop.Iteration b regs s root d i x l cnt)
    (reserve : Reserve b s.mem root y history) (empty : Pages b s.mem [] old)
    (ro : ReadOnly img s.mem) (request : Loop.Requested b s t root d i f l) :
    Input img b t root d old y := by
  obtain ⟨u,enter,ready,call⟩ := request.trace
  have room := ready.room
  have pages := (empty.stack p enter.writes iter.point.below).stack p call.writes room.below
  have saved := (reserve.stack p enter.writes iter.point.below).stack p call.writes room.below
  have low : 48 ≤ d := by omega
  exact ⟨⟨call.request.1,call.request.2,call.stack,
    (call.upper 3 (by decide)).trans ((enter.keeps 3 (by decide)).trans iter.gp),
    ⟨⟨room.aligned,low,Nat.le_trans (Nat.le_add_right d _) room.upper⟩,depth⟩,
    call.space enter.live.space,pages.stock.contents.borrow,pages.stock.contents.count,saved.borrow⟩,
    ⟨history,saved⟩,pages,fun {_ _} hit => request.ro iter.point ro hit⟩

end M0.Runtime.Kspace.Table.Replenish
