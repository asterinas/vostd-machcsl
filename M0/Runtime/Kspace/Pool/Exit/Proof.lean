import M0.Runtime.Kspace.Pool.Exit.Spec
import M0.Runtime.Kspace.Pool.Return.Link

/-! The lock byte and the pool borrow are disjoint. Publishing the
available amount preserves the original allocation result. -/
namespace M0.Runtime.Kspace.Pool.Exit
open MachCSL M0.Early M0.Mapped Allocation Metadata.Borrow FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s t : State} {r : RegMap} {total : PAddr}

namespace Post
variable (h : Post r s t total)
include h

theorem result : t.regs.get 10 = s.regs.get 19 ∧ t.regs.get 11 = s.regs.get 20 ∧
    t.regs.get 3 = s.regs.get 3 ∧
    ∀ k ∈ [1,2,8,9,18,19,20,21,22], t.regs.get k = r.get k := by
  obtain ⟨_,rel,ret⟩ := h.trace
  exact ⟨ret.tag.trans (rel.keeps 19 (by decide)),ret.addr.trans (rel.keeps 20 (by decide)),
    ret.gp.trans (rel.keeps 3 (by decide)),ret.regs⟩

theorem published : Word t.mem buddySizePA 8 total ∧ Word t.mem Buddy.totalPA 8 total ∧
    Word t.mem buddyLockPA 4 0 ∧ Word t.mem Pool.borrowPA 8 0 := by
  obtain ⟨_,rel,ret⟩ := h.trace
  exact ⟨ret.writes.keep rel.published (by decide +kernel),ret.writes.keep rel.count (by decide +kernel),
    ret.writes.keep rel.unlocked (by decide +kernel),ret.released⟩

theorem shape : Shape s.mem t.mem := by
  obtain ⟨_,rel,ret⟩ := h.trace
  obtain ⟨_,amount,lock⟩ := rel.writes
  exact (amount.toShape.trans lock.toShape).trans ret.writes.toShape

theorem keep {a n x} (old : Word s.mem a n x)
    (size : apart buddySizePA 8 a n := by decide +kernel)
    (lock : apart buddyLockPA 1 a n := by decide +kernel)
    (borrow : apart Pool.borrowPA 8 a n := by decide +kernel) : Word t.mem a n x := by
  obtain ⟨_,rel,ret⟩ := h.trace
  exact ret.writes.keep (rel.keep old size lock) borrow

end Post

theorem run [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready r s total) (full : Whole buddyLockPA 4 s.mem) :
    ∃ t, Binary.path phys K cpu cfg entry (s.own cpu) rows (Return.exitPC r) (t.own cpu) ∧
      Post r s t total := by
  obtain ⟨u,first,rel⟩ := Release.run h.release full
  obtain ⟨t,last,ret⟩ := Return.run (h.restore.released h.sp rel)
  have unlock := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ first
  have pop := Early.run_pathWith bank cpu cfg hc access _ _ _ _ _ last
  exact ⟨t,unlock.append pop,⟨u,rel,ret⟩⟩

end M0.Runtime.Kspace.Pool.Exit
