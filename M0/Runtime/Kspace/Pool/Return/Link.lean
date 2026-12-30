import M0.Runtime.Kspace.Pool.Return.Proof
import M0.Runtime.Kspace.Pool.Release.Link

/-! Recover the eight caller slots after the global lock has been
released. The epilogue contract itself permits arbitrary call sites,
stack addresses and CPU-local pool addresses. -/
namespace M0.Runtime.Kspace.Pool.Return
open MachCSL M0.Early M0.Mapped Metadata Metadata.Borrow Allocation FrameAllocator Iris
open Report (Word)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {s t : State} {r : RegMap} {pool total : PAddr}

private theorem layout : ∀ x ∈ Save.slots, x.1 ≠ 2 ∧
    legal (slotVA Pool.stack x) 8 imageBank = true ∧
    apart Pool.borrowPA 8 (physical (slotVA Pool.stack x)) 8 ∧
    apart buddySizePA 8 (physical (slotVA Pool.stack x)) 8 ∧
    apart buddyLockPA 1 (physical (slotVA Pool.stack x)) 8 := by decide +kernel

theorem ready (stack : s.regs.get 2 = Pool.stack) (caller : r.get 2 = Next.allocSP)
    (ptr : s.regs.get 21 = KA.localPool) (held : Word s.mem Pool.borrowPA 8 (-1))
    (saved : ∀ x ∈ Save.spills r, Word s.mem (physical x.1) 8 x.2) :
    Ready r s KA.localPool := by
  refine ⟨by rw [stack,caller]; rfl,ptr,⟨by decide +kernel,held⟩,?_,?_⟩
  · intro x hx
    rw [stack]
    obtain ⟨ne,ok,_⟩ := layout x hx
    have word := saved _ (List.mem_map_of_mem (f := fun y : BitVec 5 × BitVec 12 =>
      ((r.set 2 Pool.stack).get 2 + y.2.signExtend 64,(r.set 2 Pool.stack).get y.1)) hx)
    have sameReg : (r.set 2 Pool.stack).get x.1 = r.get x.1 := by
      simp only [RegMap.get,RegMap.set,ite_eq_right ne]
    exact ⟨ok,by rw [← sameReg]; exact word⟩
  intro x hx
  rw [stack]
  exact (layout x hx).2.2.1

theorem Ready.released (h : Ready r s KA.localPool) (sp : s.regs.get 2 = Pool.stack)
    (rel : Release.Post s t Buddy.base total) : Ready r t KA.localPool := by
  have sameSP := rel.keeps 2 (by decide)
  refine ⟨sameSP.trans h.sp,(rel.keeps _ (by decide)).trans h.ptr,
    ⟨h.held.1,rel.keep h.held.2⟩,?_,?_⟩
  · intro x hx
    rw [sameSP]
    refine ⟨(h.saved x hx).1,rel.keep (h.saved x hx).2 ?_ ?_⟩
    · rw [sp]; exact (layout x hx).2.2.2.1
    · rw [sp]; exact (layout x hx).2.2.2.2
  intro x hx
  rw [sameSP]
  exact h.disjoint x hx

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready r s pool) : (contract (GF := GF) cpu r s pool).Valid phys K cpu cfg :=
  Segment.valid cpu hc bank access (run h)

end M0.Runtime.Kspace.Pool.Return
