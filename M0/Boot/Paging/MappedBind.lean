import M0.Boot.Paging.Mapped

/-! Compose an existential function postcondition with a caller that
uses the returned state and the pure facts supplied by the callee. -/
namespace M0.Mapped
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {a b d : PAddr} {xs ys : Switch.Code} {P R : IProp GF}

theorem path.bind {α : Type} {post : α → Prop} {own : α → IProp GF}
    (first : path cpu c a P xs b iprop(∃ t : α, ⌜post t⌝ ∗ own t))
    (cont : ∀ t, post t → path cpu c b (own t) ys d R) :
    path cpu c a P (xs ++ ys) d R := by
  refine first.append ?_
  intro img ok
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨%t,%fact,Ht⟩,HΦ⟩
  iapply cont t fact img ok
  iframe Hw Hc Hclk Hp HT Ht HΦ

end M0.Mapped
