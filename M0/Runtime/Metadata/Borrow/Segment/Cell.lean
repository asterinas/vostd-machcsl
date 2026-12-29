import M0.Runtime.Metadata.Borrow.Segment.Contract
import M0.Runtime.Metadata.Borrow.Skip.Proof

/-! Lend a single page-table word to a checked run and return it with
the resulting value. No bytes of the borrowed entry become part of the
ordinary stack and data spans. -/
namespace M0.Runtime.Metadata.Borrow.Segment.Cell
open MachCSL M0.Early M0.Mapped Allocation
open PadIntegral (Read)
open Iris Iris.BI Iris.ProofMode

variable {s : State} {pa va pte : PAddr} {bank : RamBank}

theorem word (s : State) (pa pte : PAddr) :
    Report.Word (Skip.withEntry pa pte s).mem pa 8 pte := by
  apply (head_word (s := ⟨pa,8,nthByte (n := 8) pte⟩) (by simp [Span.covers])).mpr
  rw [Span.read,Span.offset]
  simp only [Nat.sub_self]
  exact Geometry.Conditions.pack_eq _

theorem here (s : State) (pte : PAddr) (legal : Early.legal va 8 bank = true)
    (eq : physical va = pa) : Read bank (Skip.withEntry pa pte s).mem va 8 pte :=
  ⟨legal,by rw [eq]; exact word ..⟩

theorem far {x : PAddr} (h : Read bank s.mem va 8 x)
    (sep : apart pa 8 (physical va) 8) :
    Read bank (Skip.withEntry pa pte s).mem va 8 x := by
  refine ⟨h.1,(cons_word (s := ⟨pa,8,nthByte (n := 8) pte⟩) ?_).mpr h.2⟩
  intro hit
  simp only [Span.covers,Bool.and_eq_true,decide_eq_true_eq] at hit
  unfold apart at sep
  omega

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (pc pf : PAddr) (xs : List Site) (s : State)
    (pa old new : PAddr) (post : State → Prop) : Binary.Contract GF where
  entry := pc
  exitPC := pf
  code := Early.code xs
  pre := iprop(s.own cpu ∗ bytesPointsTo pa 8 (DFrac.own 1) old)
  post := iprop% ∃ t : State, ⌜post t⌝ ∗ t.own cpu ∗ bytesPointsTo pa 8 (DFrac.own 1) new

theorem valid [BootWindow] {cfg : MConf} {K : IProp GF} {old new : PAddr}
    {pc pf : PAddr} {xs : List Site} {post : State → Prop}
    (cpu : CPU) (hc : Config (GF := GF) cfg)
    (covered : bank.Within machine.ram) (access : Mapped.Access cpu cfg K)
    (exec : ∃ t, Early.run pc (Skip.withEntry pa old s) xs bank =
      some (pf,Skip.withEntry pa new t) ∧ post t) :
    (contract (GF := GF) cpu pc pf xs s pa old new post).Valid phys K cpu cfg := by
  obtain ⟨t,steps,done⟩ := exec
  have path := Early.run_pathWith covered cpu cfg hc access _ _ _ _ _ steps
  unfold Binary.Contract.Valid
  dsimp only [contract]
  have own (x : PAddr) : bytesPointsTo (GF := GF) pa 8 (DFrac.own 1) x =
      (Span.mk pa 8 (nthByte (n := 8) x)).own := rfl
  rw [own,own]
  apply Binary.path.consequence path
  · unfold Skip.withEntry State.own
    simp only [owns]
    iintro ⟨⟨Hr,Hm⟩,Hpte⟩
    iframe Hr Hpte Hm
  unfold Skip.withEntry State.own
  simp only [owns]
  iintro ⟨Hr,Hpte,Hm⟩
  iexists t
  iframe Hr Hm Hpte
  ipureintro
  exact done

end M0.Runtime.Metadata.Borrow.Segment.Cell
