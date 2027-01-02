import M0.Runtime.Late.Rcu.Claim.Attempt

/-! A guarded backward branch using the live image mapping. The proof does
not require SC to succeed within any fixed number of attempts. -/
namespace M0.Runtime.Late.Rcu.Claim
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Kspace.Table.Boot

set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {K : IProp GF} {root : BitVec 44}
    {pc bodyPC pf : PAddr} {P Q : IProp GF}

theorem retryAt [BootWindow] {i : Binary.Row} {body : Binary.Code} {J : Bool → IProp GF}
    (hc : KernelResume.Switch.Configured (GF := GF) c root) (a : Probe.Access cpu c K)
    (f : Probe.Fetch bodyPC)
    (hbody : Binary.path phys K cpu c pc P body bodyPC iprop(∃ ok : Bool, J ok))
    (hbranch : ∀ ok : Bool, execSpecPP cpu (.own 1) .Supervisor c .Supervisor c
      i.op.ast bodyPC (i.npc bodyPC) (if ok then pf else pc)
      iprop(K ∗ J ok) iprop(K ∗ (if ok then Q else P))) :
    Binary.path phys K cpu c pc P (body ++ [(bodyPC,i)]) pf Q := by
  intro img h
  rw [Binary.codeOK_append,Bool.and_eq_true] at h
  obtain ⟨okBody,okBranch⟩ := h
  rw [Binary.codeOK,Bool.and_eq_true,beq_iff_eq] at okBranch
  specialize hbody img okBody
  unfold Binary.resumeAt at hbody ⊢
  iintro ⟨#Hw,Hc,Hclk,Hp,HT,HP,HΦ⟩
  iloeb as IH
  have split := Binary.windows_append (GF := GF) phys img body [(bodyPC,i)]
  rw [Binary.windows] at split
  icases split $$ Hw with ⟨Hx,Hy,_⟩
  iapply hbody
  iframe Hx Hc Hclk Hp HT HP
  iintro Hc Hclk Hp HT ⟨%ok,HJ⟩
  have hi : transSpecX cpu c K (bodyPC + 2) (phys bodyPC + 2) := by
    rw [← f.linear]
    exact a.fetch _ f.hi
  iapply (wpLoop_sT_instr cpu c c hc.hok.1 hc.hmie hc.he .Supervisor (Or.inl rfl)
    bodyPC (phys bodyPC) _ i.rvc i.op.ast K _ _ (a.fetch _ f.lo) hi (hbranch ok))
  iframe Hc Hclk Hp HT HJ
  isplitl [Hy]
  · iapply (Binary.text_instr img bodyPC (phys bodyPC) i okBranch.1
      (BootWindow.ram f.ram) f.aligned f.offset)
    iexact Hy
  inext
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · iintro Hc Hclk Hp ⟨HT,HP⟩
    iapply IH $$ Hc Hclk Hp HT HP HΦ
  iintro Hc Hclk Hp ⟨HT,HQ⟩
  iapply HΦ $$ Hc Hclk Hp HT HQ

end M0.Runtime.Late.Rcu.Claim
