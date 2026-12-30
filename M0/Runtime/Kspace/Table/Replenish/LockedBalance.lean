import M0.Runtime.Kspace.Table.Replenish.LockedState
import M0.Runtime.Kspace.Pool.Balance.Link
import M0.Runtime.Kspace.Pool.Release.Link
import M0.Runtime.Kspace.Pool.Return.Spec
import M0.Runtime.Kspace.Refill.Issued

/-! The guarded call observes the byte amount after a successful
allocation or the original amount on exhaustion. Local bytes can be
nonzero even though none of the lists at order three or above matched. -/
namespace M0.Runtime.Kspace.Table.Replenish.Locked
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)
open Pool Pool.Transfer
open Pool.Transfer.Pools (View)
open Cache.Refill (poolSP)
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

variable {img : Image} {b : BootConfig} {s t u v w : State} {root old : PAddr}
    {d : Nat} {y : View} {r q : RegMap}

theorem MemoryPost.keep (m : MemoryPost t w d y) {a k x} (word : Word t.mem a k x)
    (ext : Global.Shared a k := by unfold Global.Shared; decide +kernel)
    (lock : apart buddyLockPA 4 a k := by decide +kernel) : Word w.mem a k x :=
  m.shared word ext lock

theorem ready (p : Plan b) (h : Prior img b s t root d old y r q) (f : Fallback b t w d y q) :
    Balance.Ready w (globalBalance y d b.harts) := by
  have reg := registers h f
  have mem := memory h f
  have room := h.input.ready.room
  have ptr := (Transfer.Slots.slot (d-192) (by have := room.align; omega)
    (by have := room.low; have := room.upper; omega)).1.1
  have amount := mem.keep h.post.held.stored.localAmount
  refine ⟨reg.lists,reg.slot,⟨room.tag.1,mem.stamp⟩,?_,⟨ptr,mem.guard⟩,
    ⟨?_,mem.total⟩,⟨?_,mem.keep h.cpus⟩,Refill.positive p,
    ⟨?_,amount⟩⟩ <;> (try dsimp only [globalBalance]) <;> decide +kernel

abbrev Balanced (w u : State) (y : View) (d cpus : Nat) :=
  Balance.Post w u (globalBalance y d cpus)

def target (y : View) (d cpus : Nat) :=
  (globalBalance y d cpus).move.elim Pool.Return.entry Balance.transferPC

def rows := Balance.rows ++ Release.rows

theorem Balanced.release (step : Balanced w u y d b.harts)
    (p : Plan b) (h : Prior img b s t root d old y r q) (f : Fallback b t w d y q) :
    Release.Ready u Buddy.base (Serve.amount y.g 3) := by
  have reg := registers h f
  have mem := memory h f
  have args := ready p h f
  have stack := (step.keeps 2 (by decide)).trans reg.sp
  refine ⟨(step.keeps 22 (by decide)).trans reg.global,?_,?_,?_,?_,?_,?_⟩
  · rw [stack,step.mem]; exact args.tag
  · rw [stack,step.mem]; exact args.guard
  · rw [step.mem]; exact args.amount
  · rw [step.mem]; exact ⟨_,mem.keep h.post.held.globalSize⟩
  · rw [step.mem]; exact mem.lock
  constructor <;> decide +kernel

theorem returnPC
    (h : Prior img b s t root d old y r q) (f : Fallback b t w d y q)
    (stay : (globalBalance y d b.harts).move = none) :
    (globalBalance y d b.harts).exitPC w = Release.entry := by
  rw [Balance.Inputs.exitPC,stay,(registers h f).ra]
  kernel_rfl

theorem run [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx] {cfg : MConf} {K : IProp GF}
    (cpu : CPU) (hc : Config (GF := GF) cfg) (image : imageBank.Within machine.ram)
    (access : Mapped.Access cpu cfg K) (p : Plan b) (h : Prior img b s t root d old y r q)
    (f : Fallback b t w d y q) :
    ∃ u, Binary.path phys K cpu cfg Balance.entry (w.own cpu) Balance.rows
      ((globalBalance y d b.harts).exitPC w) (u.own cpu) ∧ Balanced w u y d b.harts :=
  Balance.run cpu hc image access (ready p h f)

end M0.Runtime.Kspace.Table.Replenish.Locked
