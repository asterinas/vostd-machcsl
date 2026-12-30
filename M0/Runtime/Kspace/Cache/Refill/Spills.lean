import M0.Runtime.Kspace.Cache.Refill.Memory
import M0.Runtime.Kspace.Pool.LocalReturn.Spec

/-! The return chain has three distinct owners: the local allocator,
the containing pool, and the frame allocator. Keep their register
snapshots separate from the live memory obligations. -/
namespace M0.Runtime.Kspace.Cache.Refill
open MachCSL M0.Early Allocation Metadata Metadata.Borrow
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

structure Called (r q : RegMap) (d : Nat) : Prop where
  ra : q.get 1 = Pool.Order.returnPC
  sp : q.get 2 = poolSP d
  bytes : q.get 8 = 32768
  order : q.get 9 = 3
  localPool : q.get 18 = base
  pool : q.get 21 = KA.localPool
  global : q.get 22 = KA.globalPoolSize
  upper : ∀ k ∈ [23,24,25,26,27], q.get k = r.get k

structure Caller (s : State) (r : RegMap) (d : Nat) : Prop where
  ra : r.get 1 = Enter.returnPC
  sp : r.get 2 = allocatorSP d
  cache : r.get 18 = Next.cacheSlot
  gp : r.get 3 = KA.cpuLocal
  sie : r.get 9 = 0
  size : r.get 8 = 4096
  page : r.get 19 = 4096
  upper : ∀ k ∈ [20,21,22,23,24,25,26,27], r.get k = s.regs.get k

structure Suspended (initial r : RegMap) (d : Nat) (m : Memory) : Prop where
  frame : Restore.Saved initial (allocatorSP d) m
  saved : PoolSaved d r m
  held : Word m Pool.borrowPA 8 (-1)
  cache : Word m Enter.borrowPA 8 (-1)

structure SavedAt (initial r : RegMap) (d : Nat) (m : Memory) : Prop
    extends Suspended initial r d m where
  tag : Word m (stamp d) 1 2

variable {s t : State} {d : Nat}

theorem Room.boundsFrame (h : Room d) {i} (hi : i ∈ Next.allocSave) :
    (Request.first d).toNat ≤ (physical (allocatorSP d + i.2.signExtend 64)).toNat ∧
      (physical (allocatorSP d + i.2.signExtend 64)).toNat + 8 ≤ (Request.first d).toNat + 40 :=
  of_decide_eq_true (List.all_eq_true.mp h.area.bounds _ (List.mem_map_of_mem hi))

theorem Room.boundsPool (h : Room d) {i} (hi : i ∈ Pool.Save.slots) :
    (poolFirst d).toNat ≤ (physical (poolSP d + i.2.signExtend 64)).toNat ∧
      (physical (poolSP d + i.2.signExtend 64)).toNat + 8 ≤ (poolFirst d).toNat + 64 :=
  of_decide_eq_true (List.all_eq_true.mp h.pool.bounds _ (List.mem_map_of_mem hi))

theorem Post.spills (post : Post s t d) (h : Ready s d) :
    ∃ r q, Pool.LocalReturn.Ready t q ∧ Called r q d ∧ Caller s r d ∧ SavedAt s.regs r d t.mem := by
  obtain ⟨u,v,w,x,y,jump,enter,save,borrow,order,upper,frame⟩ := post.steps
  obtain ⟨l₁,l₂,l₃⟩ := h.room.belowCaller
  have endAt := h.room.below
  have cache : initRoPA.toNat ≤ Enter.borrowPA.toNat := by decide +kernel
  have pool : initRoPA.toNat ≤ Pool.borrowPA.toNat := by decide +kernel
  have child : y.regs.get 2 + Pool.Miss.frameShift = localSP d :=
    (congrArg (· + Pool.Miss.frameShift) (order.sp.trans borrow.sp)).trans h.room.localStep
  have bridge {a z} (word : Word w.mem a 8 z)
      (low : (poolFirst d).toNat ≤ a.toNat) (high : a.toNat + 8 ≤ initRoPA.toNat) :
      Word t.mem a 8 z := by
    apply frame.writes.keep _ (.inl (show (localFirst d).toNat + 104 ≤ a.toNat by omega))
    rw [order.mem]
    exact borrow.keep word (.inr (Nat.le_trans high pool))
      (.inl (show (stamp d).toNat + 1 ≤ a.toNat by omega))
  have held := post.held h
  refine ⟨v.regs,y.regs,⟨frame.sp.trans child.symm,by rw [child]; exact frame.saved⟩,
    ⟨order.ra,order.sp.trans borrow.sp,order.s0.trans borrow.size,order.savedOrder,
      order.savedPool,order.s5.trans borrow.pool,order.global,?_⟩,
    ⟨enter.ra,enter.sp.trans (jump.sp.trans (h.room.position h.stack)),enter.cache,
      enter.gp.trans ((jump.keeps 3 (by decide)).trans h.gp),
      (enter.keeps 9 (by decide)).trans jump.sie,enter.size,enter.page,?_⟩,
    ⟨?_,?_,held.2,held.1⟩,?_⟩
  · intro j hj
    have notin : j ∉ [11,12,13] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with h|h|h|h|h <;> subst j <;> decide
    exact (upper j hj).trans ((borrow.keeps j notin).trans (save.upper j hj))
  · intro j hj
    exact (enter.keeps j (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with h|h|h|h|h|h|h|h <;> subst j <;> decide)).trans
      (jump.keeps j (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with h|h|h|h|h|h|h|h <;> subst j <;> decide))
  · intro i hi
    obtain ⟨lo,up⟩ := h.room.boundsFrame hi
    have snap := h.room.saved h.stack h.space
    rw [← jump.mem,h.room.position h.stack] at snap
    have old := snap i hi
    refine ⟨old.1,bridge ?_ (by omega) (by omega)⟩
    exact save.writes.keep (enter.writes.keep old.2 (.inr (by omega))) (.inl (Nat.le_trans l₃ lo))
  · intro i hi
    obtain ⟨lo,up⟩ := h.room.boundsPool hi
    exact ⟨(save.saved i hi).1,bridge (save.saved i hi).2 lo (by omega)⟩
  apply frame.writes.keep _ (.inl l₁)
  rw [order.mem]
  exact borrow.tag

end M0.Runtime.Kspace.Cache.Refill
