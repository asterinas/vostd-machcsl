import M0.Boot.Paging.Mapped

/-! Persistent code windows need to be checked and owned only once,
even when a loop executes the same code multiple times. -/

namespace M0.Mapped
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

variable [platform : Board]
variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  {cpu : CPU} {c : MConf} {pc pc' pf : Addr} {P P' Q : IProp GF}
  {xs ys : Switch.Code}

/-- Allow a branch to skip a suffix of the shared code. -/
theorem path.skipSuffix (hx : path cpu c pc P xs pf Q) (ys : Switch.Code) :
    path cpu c pc P (xs ++ ys) pf Q := by
  intro img h
  rw [codeOK_append, Bool.and_eq_true] at h
  iintro ⟨Hw, Hc, Hclk, Hp, HT, HP, HΦ⟩
  icases windows_append img xs ys $$ Hw with ⟨Hx, _⟩
  iapply (hx img h.1)
  iframe Hx Hc Hclk Hp HT HP HΦ

/-- Chain two executions that use the same physical instruction bytes. -/
theorem path.reuse (hx : path cpu c pc P xs pc' P') (hy : path cpu c pc' P' xs pf Q) :
    path cpu c pc P xs pf Q := by
  intro img h
  specialize hx img h
  specialize hy img h
  unfold resumeAt at hx hy ⊢
  iintro ⟨#Hw, Hc, Hclk, Hp, HT, HP, HΦ⟩
  iapply hx
  iframe Hw Hc Hclk Hp HT HP
  iintro Hc Hclk Hp HT HP
  iapply hy
  iframe Hw Hc Hclk Hp HT HP HΦ

end M0.Mapped
