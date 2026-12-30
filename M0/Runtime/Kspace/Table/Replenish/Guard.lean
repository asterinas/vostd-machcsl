import M0.Runtime.Kspace.Table.Replenish.Prior
import M0.Runtime.Kspace.Pool.LocalReturn.Caller
import M0.Runtime.Kspace.Pool.Acquire.Link
import M0.Runtime.Kspace.Pool.GlobalCall.Proof
import M0.Runtime.Kspace.Pool.Transfer.Global.Link

/-! The local search failed. Acquire the global lock before
calling the global allocator, keeping the old caller spills and
both inventories separate from the new guard. -/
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

def guardRows := (code (LocalReturn.call false) ++ Pool.Acquire.rows) ++ code GlobalCall.invoke

structure Guarded (s t : State) (d : Nat) (q : RegMap) : Prop where
  trace : ∃ u v, LocalReturn.Returned false s q u ∧ Pool.Acquire.Post u v ∧
    GlobalCall.Guard v t KA.globalPoolSize (poolSP d)

theorem place (room : Cache.Refill.Room d) :
    (physical (poolSP d)).toNat = initStackPA.toNat + (d-192) ∧
    (physical (poolSP d)).toNat + 9 ≤ initRoPA.toNat := by
  have al := room.align
  have lo := room.low
  have hi := room.upper
  have base := (Transfer.Slots.slot (d-192) (by omega) (by omega)).2
  have endAt : initStackPA.toNat + initStackSize ≤ initRoPA.toNat := by decide +kernel
  exact ⟨base,by rw [poolSP,base]; omega⟩

theorem guardArgs (h : Prior img b s t root d old y r₀ q)
    (ret : LocalReturn.Returned false t q u) (lock : Pool.Acquire.Post u v) :
    GlobalCall.Ready v KA.globalPoolSize (poolSP d) := by
  have room := h.input.ready.room
  have al := room.align
  have lo := room.low
  have hi := room.upper
  obtain ⟨ptr,addr⟩ := Transfer.Slots.slot (d-192) (by omega) (by omega)
  obtain ⟨tag,ok,off⟩ := room.tag
  have space : Walk.StackSpace v.mem := by
    intro loc inside
    apply lock.writes.has
    rw [ret.mem]
    exact h.space inside
  refine ⟨lock.disabled,lock.lock,(lock.keeps 22 (by decide)).trans
    ((ret.regs 22 (by decide)).trans h.callee.global),
    (lock.keeps 2 (by decide)).trans ((ret.regs 2 (by decide)).trans h.callee.sp),
    ptr.1,tag,space ptr.2,Segment.narrow (space ok) (by decide),?_⟩
  rw [← show Cache.Refill.stamp d = physical (poolSP d + 8) from rfl,off,poolSP,addr]
  omega

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (image : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc image access

theorem enterGlobal (h : Prior img b s t root d old y r₀ q) :
    ∃ w, Binary.path phys K cpu cfg Miss.Return.entry (t.own cpu) guardRows
      KA.globalAllocChunk (w.own cpu) ∧ Guarded t w d q := by
  obtain ⟨u,first,ret⟩ := LocalReturn.returnToPool cpu hc image access false h.ready h.callee.ra
  have args : Pool.Acquire.Ready u := ⟨(ret.regs 22 (by decide)).trans h.callee.global,
    by rw [ret.mem]; exact h.post.held.unlocked,by decide +kernel⟩
  obtain ⟨v,second,lock⟩ := Pool.Acquire.run cpu hc image access args
  obtain ⟨w,invoke,call⟩ := GlobalCall.guard (guardArgs h ret lock)
  have last := Early.run_pathWith image cpu cfg hc access _ _ _ _ _ invoke
  exact ⟨w,(first.append second).append last,u,v,ret,lock,call⟩

end M0.Runtime.Kspace.Table.Replenish
