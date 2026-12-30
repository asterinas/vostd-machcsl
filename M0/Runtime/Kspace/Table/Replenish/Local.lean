import M0.Runtime.Kspace.Table.Replenish.Prior
import M0.Runtime.Kspace.Pool.LocalTake.Link
import M0.Runtime.Kspace.Pool.LocalBalance.Link

/-! The first eligible local list is nonempty. Use its actual head and
the absence of earlier candidates to establish the split contract.
The split may have zero iterations. -/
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

def order (y : View) := Select.selected y.l 3
def localRows := (LocalTake.rows ++ code Miss.Return.test) ++ LocalBalance.rows

def Taken (b : BootConfig) (s t : State) (d : Nat) (y : View) (q : RegMap) :=
  ∃ a xs v, LocalTake.Ready b s q (d-384) 3 (order y) a xs Local.primary y.g y.l ∧
    LocalTake.Post b s v q (d-384) 3 (order y) a Local.primary y.g y.l ∧
    BalanceCall.Post (v.set 19 1) t

theorem Prior.matching (h : Prior img b s t root d old y r₀ q) (hit : order y < 18) :
    ∃ a xs, LocalTake.Ready b t q (d-384) 3 (order y) a xs Local.primary y.g y.l := by
  obtain ⟨a,xs,head,ready⟩ := h.post.matched hit
  obtain ⟨_,_,scan⟩ := h.post.trace
  have room := h.input.ready.room
  have align := room.align
  have hi := room.upper
  have lo := h.deep
  refine ⟨a,xs,ready,h.ready,?_,by omega,by omega,by omega,h.space,h.post.held.stored,
    LocalTake.primary,head,scan.earlier,?_,h.post.held.bounds,h.dispatch,h.bound⟩
  · rw [h.callee.sp]
    exact room.localStep
  exact h.post.held.localInventory _ (Nat.lt_trans hit (by decide)) a
    (by rw [order,head]; exact List.mem_cons_self)

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem takeLocal (h : Prior img b s t root d old y r₀ q) (hit : order y < 18) :
    ∃ w, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Select.foundPC
      (t.own cpu) localRows KA.poolBalance (w.own cpu) ∧ Taken b t w d y q := by
  obtain ⟨a,xs,ready⟩ := h.matching hit
  obtain ⟨v,path,done⟩ := LocalTake.run (rsw := rsw) cpu hc image p cov ram ready
  rw [h.callee.ra, show jumpPc Order.returnPC = Order.returnPC by decide +kernel] at path
  have access := Tree.access cpu hc b rsw
  have test := Early.run_pathWith image cpu cfg hc access _ _ _ _ _
    (LocalReturn.branch true v.regs v.mem done.tag)
  have args : LocalBalance.Ready (v.set 19 1) 3 :=
    ⟨⟨⟨by decide,(done.regs 9 (by decide)).trans h.callee.order,done.tag⟩,rfl⟩,
      (done.regs 8 (by decide)).trans h.callee.bytes⟩
  obtain ⟨w,last,post⟩ := LocalBalance.run cpu hc image access args
  exact ⟨w,(path.append test).append last,a,xs,v,ready,done,post⟩

end M0.Runtime.Kspace.Table.Replenish
