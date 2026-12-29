import MachCSL.Binary.Function

/-! Compose a path with a continuation chosen from the returned state.
The translation resource may record PTE writes made before the call. -/
namespace MachCSL.Binary
open LeanRV64D Iris Iris.BI Iris.ProofMode

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    {cpu : CPU} {c : MConf} {a b d : Addr} {xs ys : Code} {P R T : IProp GF}
    {phys : Addr → Addr} {α : Type} {post : α → Prop} {own : α → IProp GF}

theorem path.bind
    (first : path phys T cpu c a P xs b iprop(∃ t : α, ⌜post t⌝ ∗ own t))
    (cont : ∀ t, post t → path phys T cpu c b (own t) ys d R) :
    path phys T cpu c a P (xs ++ ys) d R := by
  refine first.append ?_
  intro img ok
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨%t,%fact,Ht⟩,HΦ⟩
  iapply cont t fact img ok
  iframe Hw Hc Hclk Hp HT Ht HΦ

/-- The caller retains a frame until the returned state determines
which of its resources the next path needs. -/
theorem path.bindFrame
    (first : path phys T cpu c a P xs b iprop(∃ t : α, ⌜post t⌝ ∗ own t))
    (F : IProp GF)
    (cont : ∀ t, post t → path phys T cpu c b iprop(own t ∗ F) ys d R) :
    path phys T cpu c a iprop(P ∗ F) (xs ++ ys) d R := by
  refine (first.frame F).append ?_
  intro img ok
  iintro ⟨Hw,Hc,Hclk,Hp,HT,⟨⟨%t,%fact,Ht⟩,HF⟩,HΦ⟩
  iapply cont t fact img ok
  iframe Hw Hc Hclk Hp HT Ht HF HΦ

end MachCSL.Binary
