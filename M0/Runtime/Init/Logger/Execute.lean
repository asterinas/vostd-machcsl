import M0.Runtime.Init.Logger.Release

/-! Join the callback, lookup, state transition and publication. -/
namespace M0.Logger
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384


variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

include hc

theorem execute (r : RegMap) (vs ro dt xs : Bytes)
    (hs : r.get 2 = KernelInit.linked.second) (hr : table.matchesBytes ro = true) :
    path (GF := GF) cpu c start
      iprop((gprFile cpu r ∗ owns (argsMem vs)) ∗ owns (work ro dt) ∗ flag 0 ∗ block objectPA 16 xs)
      extraRows retPC
      iprop(result (r.get 3) cpu ∗ owns (levels ro dt) ∗ owns (argsMem vs)) := by
  obtain ⟨q,hq,hi,ha⟩ := load_check r vs hs
  have h1 := run_path cpu c hc _ _ _ _ _ ha
  have h2 := parse cpu hc q
  have h3 := run_path cpu c hc _ _ _ _ _ (setup_check (q.set 1 afterCall) ro dt hr)
  have h4 := publish cpu hc q xs hq hi
  have hg : q.get 3 = r.get 3 := run_preserves (k := 3) (by decide +kernel) ha
  rw [hg] at h4
  unfold State.own at h1 h3
  have h12 := h1.append (h2.frame _)
  refine (h12.frame _).append ?_
  refine ((h3.frame iprop(flag 0 ∗ block objectPA 16 xs ∗ owns (argsMem vs))).consequence ?_ .rfl).append ?_
  · iintro ⟨⟨Hr,Ha⟩,Hm,Hf,Hx⟩
    iframe Hr Hm Hf Hx Ha
  refine (h4.frame _).consequence ?_ .rfl
  unfold input
  iintro ⟨⟨Hr,Hl⟩,Hf,Hx,Ha⟩
  iframe Hr Hf Hx Hl Ha

end M0.Logger
