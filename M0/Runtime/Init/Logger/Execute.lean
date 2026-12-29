import M0.Runtime.Init.Logger.Release

/-! Join the callback, lookup, state transition and publication. -/
namespace M0.Logger
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

include hc

open M0.Rust.PostFdt

theorem execute (r : RegMap) (stack vs ro dt xs : Bytes)
    (hs : r.get 2 = KernelInit.linked.second) (hr : table.matchesBytes ro = true) :
    ∃ out : Bytes, path (GF := GF) cpu c start
      iprop((gprFile cpu r ∗ block KernelInit.floor Command.scratchSize stack ∗ status Command.pa 0 ∗
        owns (argsMem vs)) ∗ owns (work ro dt) ∗ flag 0 ∗ block objectPA 16 xs)
      extraRows retPC
      iprop(result (r.get 3) cpu ∗ owns (levels ro dt) ∗ Command.memory out vs) := by
  obtain ⟨q,out,hq,hg,h1⟩ := Command.run cpu hc r stack vs hs
  have h2 := run_path cpu c hc _ _ _ _ _ (setup_check q ro dt hr)
  have h3 := publish cpu hc q xs hq
  rw [hg] at h3
  unfold State.own at h2
  refine ⟨out,?_⟩
  refine (h1.frame _).append ?_
  refine ((h2.frame iprop(flag 0 ∗ block objectPA 16 xs ∗
    Command.memory out vs)).consequence ?_ .rfl).append ?_
  · iintro ⟨⟨Hr,Ha⟩,Hm,Hf,Hx⟩
    iframe Hr Hm Hf Hx Ha
  refine (h3.frame _).consequence ?_ .rfl
  unfold input
  iintro ⟨⟨Hr,Hl⟩,Hf,Hx,Ha⟩
  iframe Hr Hf Hx Hl Ha

end M0.Logger
