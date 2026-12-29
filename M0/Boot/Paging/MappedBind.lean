import MachCSL.Binary.Bind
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
    path cpu c a P (xs ++ ys) d R :=
  Binary.path.bind (phys := phys) (T := T cpu) (post := post) (own := own)
    (a := a) (b := b) (d := d) (c := c) (P := P) (xs := xs) (ys := ys) (R := R) first cont

end M0.Mapped
