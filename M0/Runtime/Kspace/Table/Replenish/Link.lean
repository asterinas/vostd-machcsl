import M0.Runtime.Kspace.Table.Replenish.Proof

/-! Issue another 32 KiB request and inspect the selected order.
The branch is a function of the local lists, not an input from the caller. -/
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

def rows := Cache.Refill.rows ++ Pool.Select.rows
def exitPC (y : View) := Pool.Select.exitPC y.l 3

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b)
include hc image p

theorem run (h : Input img b s root d old y) :
    ∃ t, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Next.allocator
      (s.own cpu) rows (exitPC y) (t.own cpu) ∧ Post img b s t root d old y := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨u,first,started⟩ := Cache.Refill.run cpu hc image access h.ready
  have saved := held p h started
  have ready : Pool.Select.Ready b u y.g y.l 3 :=
    ⟨started.order,started.pool,by decide,saved.stored⟩
  obtain ⟨t,second,done⟩ := Pool.Select.run ready
  exact ⟨t,first.append (second.path cpu hc image access),⟨u,started,done⟩,
    by rw [done.mem]; exact saved⟩

end M0.Runtime.Kspace.Table.Replenish
