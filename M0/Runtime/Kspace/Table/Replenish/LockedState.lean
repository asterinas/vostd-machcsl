import M0.Runtime.Kspace.Table.Replenish.Global
import M0.Runtime.Kspace.Table.Replenish.Schedule
import M0.Runtime.Kspace.Cache.Refill.Held
import M0.Runtime.Kspace.Pool.Serve.Proof

/-! The guarded allocation changed its free lists and may have
reused the stack below the pool's frame. Retain the actual guard,
the updated byte count and the suspended callers. -/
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

structure Registers (w : State) (y : View) (d : Nat) (r : RegMap) : Prop where
  ra : w.regs.get 1 = BalanceCall.returnPC
  sp : w.regs.get 2 = poolSP d
  gp : w.regs.get 3 = KA.cpuLocal
  lists : w.regs.get 10 = Local.primary
  slot : w.regs.get 11 = poolSP d
  tag : w.regs.get 19 = if Serve.granted y.g 3 then 1 else 0
  payload : Serve.granted y.g 3 → w.regs.get 20 = Serve.block y.g 3
  pool : w.regs.get 21 = KA.localPool
  global : w.regs.get 22 = Buddy.base
  upper : ∀ i ∈ [23,24,25,26,27], w.regs.get i = r.get i

theorem registers (h : Prior img b s t root d old y r q) (f : Fallback b t w d y q) :
    Registers w y d r := by
  obtain ⟨u,v,guard,_,done,call⟩ := f.trace
  obtain ⟨j,k,ret,lock,push⟩ := guard.trace
  have sp := (done.regs 2 (by decide)).trans push.stack
  have localPool := (done.regs 18 (by decide)).trans ((push.keeps 18 (by decide)).trans
    ((lock.keeps 18 (by decide)).trans ((ret.regs 18 (by decide)).trans h.callee.localPool)))
  have same (i : BitVec 5) (hi : i ∈ [21,22,23,24,25,26,27]) : w.regs.get i = q.get i := by
    have allowed : i ∉ [1,10,11,19,20] ∧ i ∈ [1,2,3,8,9,18,19,20,21,22,23,24,25,26,27] ∧
        i ∉ [1,10,11] ∧ i ∉ [10,11,12,13] ∧ i ∈ [1,2,8,9,18,20,21,22,23,24,25,26,27] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with e|e|e|e|e|e|e <;> subst i <;> decide
    obtain ⟨a,b,c,d,e⟩ := allowed
    exact (call.keeps i a).trans ((done.regs i b).trans ((push.keeps i c).trans
      ((lock.keeps i d).trans (ret.regs i e))))
  refine ⟨call.ra,(call.keeps 2 (by decide)).trans sp,?_,call.lists.trans localPool,
    call.guard.trans sp,call.tag.trans done.tag,fun yes => call.addr.trans (done.addr yes),
    (same 21 (by decide)).trans h.callee.pool,(same 22 (by decide)).trans h.callee.global,?_⟩
  · exact (call.keeps 3 (by decide)).trans ((done.regs 3 (by decide)).trans
      ((push.keeps 3 (by decide)).trans ((lock.keeps 3 (by decide)).trans (ret.gp.trans h.gp))))
  intro i hi
  exact (same i (List.mem_append_right [21,22] hi)).trans (h.callee.upper i hi)

structure MemoryPost (t w : State) (d : Nat) (y : View) : Prop where
  shape : Shape t.mem w.mem
  shared : ∀ {a k x}, Word t.mem a k x → Global.Shared a k → apart buddyLockPA 4 a k → Word w.mem a k x
  stack : ∀ {a k x}, Word t.mem a k x → (Cache.Refill.poolFirst d).toNat ≤ a.toNat →
    a.toNat + k ≤ initStackPA.toNat + initStackSize → Word w.mem a k x
  lock : Word w.mem buddyLockPA 4 1
  guard : Word w.mem (physical (poolSP d)) 8 Buddy.lock
  stamp : Word w.mem (physical (poolSP d + 8)) 1 0
  total : Word w.mem Buddy.totalPA 8 (Serve.amount y.g 3)

theorem memory (h : Prior img b s t root d old y r q) (f : Fallback b t w d y q) :
    MemoryPost t w d y := by
  obtain ⟨u,v,guard,_,done,call⟩ := f.trace
  obtain ⟨j,k,ret,lock,push⟩ := guard.trace
  have room := h.input.ready.room
  have al := room.align
  have hi := room.upper
  have lo := room.low
  obtain ⟨pos,low⟩ := place room
  have tag := room.tag.2.2
  have start := room.bound.1
  change (physical (poolSP d + 8)).toNat = _ at tag
  change (physical (poolSP d + 8)).toNat + 1 ≤ _ at start
  have endAt : initStackPA.toNat + initStackSize ≤ initRoPA.toNat := by decide +kernel
  have edit : Writes t.mem k.mem buddyLockPA 4 := by rw [← ret.mem]; exact lock.writes
  have before : initStackPA.toNat + initStackSize ≤ buddyLockPA.toNat := by decide +kernel
  constructor <;> rw [call.mem]
  · exact (edit.toShape.trans push.writes.toShape).trans done.effect.toShape
  · intro a k x word ext away
    exact done.keep (push.writes.keep (edit.keep word away) (.inl (Nat.le_trans low ext.1))) ext
  · intro a k x word above below
    exact done.effect.keep (push.writes.keep (edit.keep word (.inr (by omega)))
      (.inl (by omega))) (by omega) below
  · exact done.keep (push.writes.keep lock.locked (.inl (Nat.le_trans low before)))
      (by unfold Global.Shared; decide +kernel)
  · exact done.effect.keep push.lock (by omega) (by omega)
  · exact done.effect.keep push.tag (by omega) (by omega)
  rw [← Serve.current_amount]
  exact done.lists.amount

end M0.Runtime.Kspace.Table.Replenish.Locked
