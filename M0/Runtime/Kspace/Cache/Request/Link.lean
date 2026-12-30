import M0.Runtime.Kspace.Cache.Request.Proof

/-! A complete cache-served allocation including both the caller's
return PC and restoration of all callee-saved registers. -/
namespace M0.Runtime.Kspace.Cache.Request
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Pool.Transfer (Slots)
open Report (Word)
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

variable {s t u v : State} {a : PAddr}
variable {d : Nat} {old : PAddr} {xs : List PAddr} {m n : Memory} {q : RegMap}
open Iris.BI Iris.ProofMode

variable [Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cfg : MConf} {K : IProp GF} (cpu : CPU) (hc : Config (GF := GF) cfg)
    (bank : imageBank.Within machine.ram) (access : Mapped.Access cpu cfg K)
include hc bank access

/-- Continue an allocation whose prologue has already executed. -/
theorem resume (h : Ready s d (xs ++ [a]) old) (entered : Next.Request.Post s u) :
    ∃ t, Binary.path phys K cpu cfg Next.exitPC (u.own cpu) Hit.rows (jumpPc (s.regs.get 1))
      (t.own cpu) ∧ Post s t d xs a old := by
  have data := h.stock.keep (spills h entered) (Separate.below h.room.below)
  obtain ⟨t,path,result,rest⟩ := Hit.takeLast cpu hc bank access (caller h entered data) data.contents
  exact ⟨t,path,post h entered result rest⟩

theorem run (h : Ready s d (xs ++ [a]) old) :
    ∃ t, Binary.path phys K cpu cfg Next.allocator (s.own cpu) rows (jumpPc (s.regs.get 1))
      (t.own cpu) ∧ Post s t d xs a old := by
  obtain ⟨u,first,entered⟩ := Next.Request.run cpu hc bank access h.align h.size
    (h.room.writable h.stack h.space)
  obtain ⟨t,last,out⟩ := resume cpu hc bank access h entered
  exact ⟨t,first.append last,out⟩

theorem valid (h : Ready s d (xs ++ [a]) old) :
    (contract (GF := GF) cpu s d xs a old).Valid phys K cpu cfg := by
  obtain ⟨t,path,out⟩ := run cpu hc bank access h
  unfold Binary.Contract.Valid
  dsimp only [contract]
  apply path.consequence .rfl
  iintro H
  iexists t
  iframe H
  ipureintro
  exact out

end M0.Runtime.Kspace.Cache.Request
