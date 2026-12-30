import M0.Runtime.Kspace.Refill.Client

/-! Commit the global balance, drop both borrows, charge exactly one
page on success and resume the kernel page-table constructor. The
two caller frames, old counter and final pool total are independent. -/
namespace M0.Runtime.Kspace.Refill
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Report (Word)
open Iris

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {img : Image} {b : BootConfig} {s t u v w : State} {r q : RegMap} {m n : Memory}

variable {old total : PAddr}

def delivery := Pool.Exit.rows ++ Cache.Complete.rows

structure Delivered (b : BootConfig) (r q : RegMap) (s t : State) (old total : PAddr) : Prop where
  client : Client b r q old s
  trace : ∃ u, Pool.Exit.Post r s u total ∧
    Cache.Complete.Post (Cache.Restore.caller q) u t (u.regs.get 11) old (success b)

namespace Delivered
variable (h : Delivered b r q s t old total)
include h

theorem keep {a k x} (word : Word s.mem a k x)
    (size : apart buddySizePA 8 a k := by decide +kernel)
    (lock : apart buddyLockPA 1 a k := by decide +kernel)
    (localPool : apart Pool.borrowPA 8 a k := by decide +kernel)
    (cache : Cache.Complete.Outside a k := by unfold Cache.Complete.Outside; decide +kernel) :
    Word t.mem a k x := by
  obtain ⟨_,unlock,post⟩ := h.trace
  exact post.keep (unlock.keep word size lock localPool) cache

theorem shape : Shape s.mem t.mem := by
  obtain ⟨_,unlock,post⟩ := h.trace
  exact unlock.shape.trans post.shape

theorem frames : Frames q t.mem := by
  obtain ⟨_,unlock,post⟩ := h.trace
  exact (h.client.frames.afterExit unlock).finish post

theorem published : Word t.mem buddySizePA 8 total ∧ Word t.mem Buddy.totalPA 8 total ∧
    Word t.mem buddyLockPA 4 0 ∧ Word t.mem Pool.borrowPA 8 0 ∧
    Word t.mem Cache.Enter.borrowPA 8 0 := by
  obtain ⟨_,unlock,post⟩ := h.trace
  obtain ⟨a,b,c,d⟩ := unlock.published
  exact ⟨post.keep a (by unfold Cache.Complete.Outside; decide +kernel),
    post.keep b (by unfold Cache.Complete.Outside; decide +kernel),
    post.keep c (by unfold Cache.Complete.Outside; decide +kernel),
    post.keep d (by unfold Cache.Complete.Outside; decide +kernel),post.borrow⟩

theorem result : t.regs.get 10 = (if granted b then 1 else 0) ∧
    (granted b → t.regs.get 11 = block b) ∧ t.regs.get 3 = KA.cpuLocal ∧
    ∀ k ∈ [1,2,8,9,18,19], t.regs.get k = (Cache.Restore.caller q).get k := by
  obtain ⟨_,unlock,post⟩ := h.trace
  obtain ⟨_,addr,gp,_⟩ := unlock.result
  exact ⟨by simpa only [success,decide_eq_true_eq] using post.tag,
    fun hit => post.payload.trans (addr.trans (h.client.caller.payload hit)),
    post.gp.trans (gp.trans h.client.caller.gp),post.restored⟩

theorem cache : Word t.mem Cache.Enter.countPA 8 (if granted b then 7 else 0) ∧
    (granted b → ∀ i, Word t.mem (physical (Cache.pageVA KA.frameCache i)) 8
      (Cache.Batch.value (block b) i)) ∧
    Word t.mem Feed.counter 8 (if granted b then old-4096 else old) := by
  obtain ⟨_,unlock,post⟩ := h.trace
  refine ⟨by simpa only [success,decide_eq_true_eq] using post.size,?_,
    by simpa only [success,decide_eq_true_eq] using post.count⟩
  intro hit i
  have slots := post.slots (by simp only [success,decide_eq_true_eq,hit]) i
  rwa [unlock.result.2.1,h.client.caller.payload hit] at slots

end Delivered

theorem deliver [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Client b r q old s) (count : Word s.mem Buddy.totalPA 8 total)
    (full : Whole buddyLockPA 4 s.mem) :
    ∃ t, Binary.path phys K cpu cfg Pool.BalanceCall.returnPC (s.own cpu) delivery
      Next.allocReturn (t.own cpu) ∧ Delivered b r q s t old total := by
  obtain ⟨u,first,unlock⟩ := Pool.Exit.run cpu hc bank access (h.exit count) full
  rw [h.caller.pc] at first
  obtain ⟨t,last,post⟩ := Cache.Complete.run cpu hc bank access (h.complete unlock)
  rw [Cache.Restore.target] at last
  exact ⟨t,first.append last,⟨h,u,unlock,post⟩⟩

end M0.Runtime.Kspace.Refill
