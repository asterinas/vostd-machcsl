import M0.Runtime.FrameAllocator.Release.Spec

/-! The stack up to the caller's SP and the serial word are the only
parts of memory modified by the two halves of the logger. Retain the
iterator, free range, trait object, current CPU and allocation counter. -/
namespace M0.Runtime.FrameAllocator
open MachCSL M0.Early Allocation Metadata.Borrow
open Report (Word)

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {img : Image} {w s t u v : State} {lo hi : PAddr}

namespace Release

def depthAt (d : WriteLog.Place) := d.top + 112
abbrev depth := depthAt .allocator

theorem limit : initStackPA.toNat + depth = (physical Take.stack).toNat := by decide +kernel

structure Footprint (m t : Memory) (d : WriteLog.Place := .allocator) : Prop extends Shape m t where
  keep : ∀ {a k x}, Word m a k x → apart initStackPA (depthAt d) a k →
    apart Rust.serialPA 4 a k → Word t a k x

theorem Footprint.ro {m t : Memory} {d : WriteLog.Place} (p : Footprint m t d) (h : ReadOnly img m) :
    ReadOnly img t := by
  intro a k hit
  have inside : initRoPA.toNat ≤ a.toNat ∧ a.toNat+k ≤ initRoPA.toNat + initRoSize :=
    View.inside_iff.mpr hit
  exact p.keep (h hit) (.inl (Nat.le_trans (by cases d <;> decide +kernel) inside.1))
    (.inr (Nat.le_trans inside.2 (by decide +kernel)))

end Release

variable {d : WriteLog.Place}

theorem WriteLog.Post.footprint (log : WriteLog.Post s t lo hi d) :
    Release.Footprint s.mem t.mem d := by
  obtain ⟨m,push,lock⟩ := log.trace
  have writes : Writes m t.mem Rust.serialPA 4 := by
    rw [lock]
    exact Writes.store _ _ _ _
  have frame : Writes s.mem m initStackPA (Release.depthAt d) :=
    push.widen (by cases d <;> decide +kernel) (by cases d <;> decide +kernel)
  exact ⟨frame.toShape.trans writes.toShape,fun old a b => writes.keep (frame.keep old a) b⟩

theorem WriteLog.Post.ro (log : WriteLog.Post s t lo hi d) (h : ReadOnly img s.mem) :
    ReadOnly img t.mem := log.footprint.ro h

namespace Release

structure Done (s v : State) (lo hi : PAddr) (d : WriteLog.Place := .allocator) : Prop where
  trace : ∃ t u, WriteLog.Post s t lo hi d ∧ Returned t u d ∧ Post s u v d

theorem done (log : WriteLog.Post s t lo hi d) (back : Returned t u d) (post : Post s u v d) :
    Done s v lo hi d := ⟨t,u,log,back,post⟩

theorem preserves (log : WriteLog.Post s t lo hi d) (post : Post s u v d)
    (k : BitVec 5) (hk : k ∉ [1,2,8,9,10,11,12,13,14])
    (saved : u.regs.get k = t.regs.get k) : v.regs.get k = s.regs.get k := by
  have out : k ∉ [1,2,8,9] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk ⊢
    exact ⟨hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1⟩
  exact (post.keeps k out).trans (saved.trans (log.keeps k hk))

namespace Done

section
variable (h : Done s v lo hi d)
include h

theorem footprint : Footprint s.mem v.mem d := by
  obtain ⟨t,u,log,back,post⟩ := h.trace
  have first := log.footprint
  have fmt : Writes t.mem u.mem initStackPA (depthAt d) :=
    back.writes.widen (Nat.le_refl _) (by cases d <;> decide +kernel)
  exact ⟨(first.toShape.trans fmt.toShape).trans post.writes.toShape,
    fun old a b => post.writes.keep (fmt.keep (first.keep old a b) a) b⟩

theorem keep {a k x} (old : Word s.mem a k x)
    (stack : apart initStackPA (depthAt d) a k := by decide +kernel)
    (port : apart Rust.serialPA 4 a k := by decide +kernel) :
    Word v.mem a k x := h.footprint.keep old stack port

theorem stack : v.regs.get 2 = d.caller := by
  obtain ⟨_,_,_,_,post⟩ := h.trace
  exact post.stack

theorem space : Walk.StackSpace v.mem := by
  obtain ⟨_,_,log,back,post⟩ := h.trace
  exact fun hit => post.writes.has (back.writes.has (log.space hit))

theorem gp : v.regs.get 3 = s.regs.get 3 := by
  obtain ⟨_,_,log,back,post⟩ := h.trace
  exact (post.keeps _ (by decide)).trans (back.gp.trans (log.keeps _ (by decide)))

theorem savedRegs (ra : s.regs.get 1 = d.ra) (k : BitVec 5) (hk : k ∈ Format.saved) :
    v.regs.get k = s.regs.get k := by
  obtain ⟨_,_,log,back,post⟩ := h.trace
  by_cases raReg : k = 1
  · subst k
    exact post.ra.trans ra.symm
  by_cases s0 : k = 8
  · subst k; exact post.s0
  by_cases s1 : k = 9
  · subst k; exact post.s1
  have rest : k ∉ [1,2,8,9,10,11,12,13,14] := by
    simp only [Format.saved,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | decide
  exact preserves log post k rest (back.result.savedRegs k hk)

end

variable {fresh : Bool} (h : Done s v lo hi)
include h

theorem globals (g : Feed.Globals img s.mem fresh) : Feed.Globals img v.mem fresh := by
  obtain ⟨_,_,_,_,post⟩ := h.trace
  refine ⟨h.footprint.ro g.ro,h.keep g.level,h.keep g.custom,post.serial,h.keep g.current,
    h.footprint.has g.count,?_,fun init => h.keep (g.source init)⟩
  apply Feed.Available.move g.available
  intro a k here old
  have full : apart initStackPA (depthAt .allocator) buddyPA buddySize ∧ apart Rust.serialPA 4 buddyPA buddySize :=
    by decide +kernel
  unfold Buddy.inside at here
  apply h.footprint.keep old <;> unfold apart at full ⊢ <;> omega

theorem saved (feed : Feed.Log.Post w s lo hi) : Feed.Saved v.mem Take.stack w.regs :=
  ⟨h.keep feed.saved.resume,h.keep feed.saved.left,h.keep feed.saved.right,
    h.keep feed.saved.count,h.keep feed.saved.index⟩

theorem ready (feed : Feed.Log.Post w s lo hi) (g : Feed.Globals img w.mem fresh)
    (code : Feed.ImageOK img) (ordered : lo ≤ hi) :
    Feed.Ready v lo hi KA.roStart KA.roStart Feed.exitPC :=
  ⟨h.stack,⟨h.keep feed.record.lo,h.keep feed.record.hi⟩,
    (h.globals (g.log feed)).method code,ordered⟩

end Done

end Release

end M0.Runtime.FrameAllocator
