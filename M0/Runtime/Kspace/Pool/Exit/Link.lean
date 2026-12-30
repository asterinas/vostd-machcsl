import M0.Runtime.Kspace.Pool.Exit.Proof

/-! The same entry handles a skipped transfer and a completed one.
The guard lives above all intervening calls. Its subword release
needs only the ownership already present in the contract. -/
namespace M0.Runtime.Kspace.Pool.Exit
open MachCSL M0.Early M0.Mapped Allocation Metadata.Borrow FrameAllocator
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

variable {r : RegMap} {s : State} {total : PAddr}

theorem ready (stack : s.regs.get 2 = Pool.stack) (caller : r.get 2 = Next.allocSP)
    (ptr : s.regs.get 21 = KA.localPool) (global : s.regs.get 22 = Buddy.base)
    (tag : Word s.mem Pool.tagPA 1 0) (guard : Word s.mem (physical Pool.stack) 8 Buddy.lock)
    (count : Word s.mem Buddy.totalPA 8 total) (size : Has s.mem buddySizePA 8)
    (locked : Word s.mem buddyLockPA 4 1) (held : Word s.mem Pool.borrowPA 8 (-1))
    (saved : ∀ x ∈ Save.spills r, Word s.mem (physical x.1) 8 x.2) :
    Ready r s total :=
  ⟨Release.ready stack global tag guard count size locked,
    Return.ready stack caller ptr held saved,stack⟩

theorem valid [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    [CurCtx] {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (h : Ready r s total) : (contract cpu r s total).Valid phys K cpu cfg := by
  unfold Binary.Contract.Valid
  dsimp only [contract]
  intro img ok
  unfold State.own Binary.resumeAt
  iintro ⟨Hw,Hc,Hclk,Hp,HK,⟨Hr,Hm⟩,HΦ⟩
  ihave %full := Segment.whole h.release.locked (by decide) $$ Hm
  obtain ⟨t,path,done⟩ := run cpu hc bank access h full
  have step := path img ok
  unfold State.own Binary.resumeAt at step
  iapply step
  iframe Hw Hc Hclk Hp HK Hr Hm
  iintro Hc Hclk Hp HK Ht
  iapply HΦ $$ Hc Hclk Hp HK
  iexists t
  iframe Ht
  ipureintro
  exact done

end M0.Runtime.Kspace.Pool.Exit
