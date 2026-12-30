import M0.Runtime.Kspace.Pool.Release.Proof
import M0.Runtime.Metadata.Borrow.Segment.Subword
import M0.Runtime.FrameAllocator.Buddy.Address

/-! Instantiate the layout at the global pool when the balance call
returns. Separation ownership of the lock word rules out a smaller
span shadowing just its low byte. -/
namespace M0.Runtime.Kspace.Pool.Release
open MachCSL M0.Early M0.Mapped Metadata.Borrow Allocation FrameAllocator
open Iris Iris.BI Iris.ProofMode
open Report (Word)

variable {s : State} {base total : PAddr}

theorem ready (sp : s.regs.get 2 = Pool.stack) (global : s.regs.get 22 = Buddy.base)
    (tag : Word s.mem Pool.tagPA 1 0) (guard : Word s.mem (physical Pool.stack) 8 Buddy.lock)
    (count : Word s.mem Buddy.totalPA 8 total) (size : Has s.mem buddySizePA 8)
    (locked : Word s.mem buddyLockPA 4 1) : Ready s Buddy.base total := by
  refine ⟨global,?_,?_,⟨by decide +kernel,count⟩,size,locked,?_⟩
  · rw [sp]; exact ⟨by decide +kernel,tag⟩
  · rw [sp]; exact ⟨by decide +kernel,guard⟩
  · constructor <;> decide +kernel

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready s base total) : (contract (GF := GF) cpu s base total).Valid phys K cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract,Segment.contract]
  intro img ok
  unfold State.own
  iintro ⟨Hw,Hc,Hclk,Hp,HK,⟨Hr,Hm⟩,HΦ⟩
  ihave %full := Segment.whole h.locked (by decide) $$ Hm
  have step := Segment.valid (post := fun t => Post s t base total) cpu hc bank access (run h full)
  unfold Binary.Contract.Valid at step
  dsimp only [Segment.contract] at step
  unfold State.own at step
  iapply step img ok
  iframe Hw Hc Hclk Hp HK Hr Hm HΦ

end M0.Runtime.Kspace.Pool.Release
