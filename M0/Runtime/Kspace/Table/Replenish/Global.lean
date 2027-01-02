import M0.Runtime.Kspace.Table.Replenish.Guard
import M0.Runtime.Kspace.Pool.BalanceCall.Link

/-! The guarded allocator can find any order from three upwards,
or exhaust the global lists. In both cases the caller invokes balance.
The guard stays on the stack through that call. -/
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
open Cache.Refill (poolSP)
open Pool.Transfer

def globalRows := (guardRows ++ Global.rows) ++ BalanceCall.rows

structure Fallback (b : BootConfig) (s t : State) (d : Nat) (y : View) (q : RegMap) : Prop where
  trace : ∃ u v, Guarded s u d q ∧ Global.Ready b y.g (d-192) 3 u ∧
    Global.Post b y.g (d-192) 3 u v ∧ BalanceCall.Post v t

namespace Guarded
variable (started : Guarded t w d q)
include started

theorem keep (room : Cache.Refill.Room d) {a k x} (word : Word t.mem a k x)
    (lo : initStackPA.toNat + initStackSize ≤ a.toNat := by decide +kernel)
    (off : apart buddyLockPA 4 a k := by decide +kernel) : Word w.mem a k x := by
  obtain ⟨u,v,ret,lock,call⟩ := started.trace
  rw [← ret.mem] at word
  exact call.writes.keep (lock.writes.keep word off) (.inl (Nat.le_trans (place room).2 lo))

theorem descriptor (p : Plan b) (room : Cache.Refill.Room d) (frame : Slot.Frame b a)
    {z k x} (word : Word t.mem z k x) (lo : (Slot.pa b a 0).toNat ≤ z.toNat) : Word w.mem z k x := by
  have high := Nat.le_trans (frame.afterDataAt p 0 (by decide)) lo
  exact started.keep room word (Nat.le_trans (by decide +kernel) high)
    (.inl (Nat.le_trans (by decide +kernel) high))

theorem copy (p : Plan b) (room : Cache.Refill.Room d) (frame : Slot.Frame b a) :
    Lists.Copy b t.mem w.mem a := by
  intro j v word idx
  have high := frame.afterDataAt p j idx
  exact started.keep room word (Nat.le_trans (by decide +kernel) high)
    (.inl (Nat.le_trans (by decide +kernel) high))

theorem stored (p : Plan b) (room : Cache.Refill.Room d) (stock : Reserve.Stored b t.mem y) :
    Reserve.Stored b w.mem y :=
  Reserve.Stored.transport stock (fun word area => started.keep room word (Nat.le_trans (by decide +kernel) area.1.1) area.2.2.1)
    (fun f _ => started.copy p room f) (fun f word => started.copy p room f word (by decide))

end Guarded

theorem prepareGlobal (p : Plan b) (h : Prior img b s t root d old y r₀ q)
    (started : Guarded t w d q) : Global.Ready b y.g (d-192) 3 w := by
  obtain ⟨u,v,ret,lock,call⟩ := started.trace
  have room := h.input.ready.room
  have al := room.align
  have lo := h.deep
  have hi := room.upper
  have edit : Writes t.mem v.mem buddyLockPA 4 := by rw [← ret.mem]; exact lock.writes
  have stock := started.stored p room h.post.held.stored
  have ord := (lock.keeps 9 (by decide)).trans ((ret.regs 9 (by decide)).trans h.callee.order)
  refine ⟨⟨call.stack,call.lists,call.order.trans ord,by decide,by omega,by omega,by omega,
    fun hit => call.writes.has (edit.has (h.space hit))⟩,by omega,Global.buckets stock,
    ⟨started.keep room h.post.held.bounds.beginAt,started.keep room h.post.held.bounds.endAt⟩,
    ⟨started.keep room h.dispatch.destructor,started.keep room h.dispatch.callback⟩,?_,?_⟩
  · intro granted
    have inv := h.post.held.inventory.copy (fun f _ => started.copy p room f)
    exact inv _ granted _ (Global.member (by decide) granted)
  intro granted
  unfold Serve.granted at granted
  have := h.capacity
  omega

theorem back (h : Prior img b s t root d old y r₀ q) (started : Guarded t u d q)
    (done : Global.Post b y.g (d-192) 3 u v) :
    BalanceCall.Ready v (decide (Serve.granted y.g 3)) 3 := by
  obtain ⟨_,_,ret,lock,call⟩ := started.trace
  refine ⟨⟨by decide,?_,?_⟩,?_⟩
  · exact (done.regs 9 (by decide)).trans ((call.keeps 9 (by decide)).trans
      ((lock.keeps 9 (by decide)).trans ((ret.regs 9 (by decide)).trans h.callee.order)))
  · simpa only [decide_eq_true_eq] using done.tag
  exact (done.regs 8 (by decide)).trans ((call.keeps 8 (by decide)).trans
    ((lock.keeps 8 (by decide)).trans ((ret.regs 8 (by decide)).trans h.callee.bytes)))

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {rsw : Nat → BitVec 2} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (p : Plan b) (cov : Descriptor.covered b)
    (ram : b.ram.Within machine.ram)
include hc image p cov ram

theorem takeGlobal (h : Prior img b s t root d old y r₀ q) :
    ∃ w, Binary.path phys (Tree.token (GF := GF) cpu b rsw) cpu cfg Miss.Return.entry
      (t.own cpu) globalRows KA.poolBalance (w.own cpu) ∧ Fallback b t w d y q := by
  have access := Tree.access cpu hc b rsw
  obtain ⟨u,enter,started⟩ := enterGlobal cpu hc image access h
  have ready := prepareGlobal p h started
  obtain ⟨v,path,done⟩ := Global.run (rsw := rsw) cpu hc image p cov ram ready
  obtain ⟨_,_,_,_,call⟩ := started.trace
  rw [call.ra,show jumpPc GlobalCall.returnPC = GlobalCall.returnPC by decide +kernel] at path
  obtain ⟨w,last,post⟩ := BalanceCall.path cpu hc image access (back h started done)
  exact ⟨w,(enter.append path).append last,⟨u,v,started,ready,done,post⟩⟩

end M0.Runtime.Kspace.Table.Replenish
