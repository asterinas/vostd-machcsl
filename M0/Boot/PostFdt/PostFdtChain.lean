import M0.Boot.PostFdt.PostFdtStatus

/-! Compose the first Once publication and second Once acquisition.
Each LR/SC back edge may retry without bound. The continuation after
the second loop receives the checked branch target only upon success. -/

namespace M0.Rust.PostFdt
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def chainRows : Switch.Code :=
  fastRows ++ (enterRows ++ startRows) ++ exchangeRows ++ (testRows ++ publishRows) ++
  releaseRows ++ (leaveRows ++ returnRows ++ earlyRows) ++ fast2Rows ++
  (enter2Rows ++ start2Rows) ++ exchange2Rows ++ test2Rows

theorem rows_eq : rows = copyRows ++ chainRows := by
  simp only [rows, chainRows, List.append_assoc]

variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def state (cpu : CPU) (r : RegMap) (xs : Block.Slots) (f e : BitVec 32) : IProp GF :=
  iprop(Block.State.own cpu ⟨r, xs⟩ ∗ status oncePA f ∗ status earlyPA e)

private theorem first {cpu : CPU} {c : MConf} {pc pf : Addr} {r t : RegMap}
    {code : Switch.Code} {f f' : BitVec 32}
    (h : path (GF := GF) cpu c pc iprop(gprFile cpu r ∗ status oncePA f) code pf
      iprop(gprFile cpu t ∗ status oncePA f')) (xs : Block.Slots) (e : BitVec 32) :
    path (GF := GF) cpu c pc (state cpu r xs f e) code pf (state cpu t xs f' e) := by
  refine (h.frame iprop(Block.cells xs ∗ status earlyPA e)).consequence ?_ ?_
  · unfold state Block.State.own
    iintro ⟨⟨Hr, Hs⟩, Hf, He⟩
    iframe Hr Hs Hf He
  · unfold state Block.State.own
    iintro ⟨⟨Hr, Hf⟩, Hs, He⟩
    iframe Hr Hs Hf He

private theorem second {cpu : CPU} {c : MConf} {pc pf : Addr} {r t : RegMap}
    {code : Switch.Code} {e e' : BitVec 32}
    (h : path (GF := GF) cpu c pc iprop(gprFile cpu r ∗ status earlyPA e) code pf
      iprop(gprFile cpu t ∗ status earlyPA e')) (xs : Block.Slots) (f : BitVec 32) :
    path (GF := GF) cpu c pc (state cpu r xs f e) code pf (state cpu t xs f e') := by
  refine (h.frame iprop(Block.cells xs ∗ status oncePA f)).consequence ?_ ?_
  · unfold state Block.State.own
    iintro ⟨⟨Hr, Hs⟩, Hf, He⟩
    iframe Hr Hs Hf He
  · unfold state Block.State.own
    iintro ⟨⟨Hr, He⟩, Hs, Hf⟩
    iframe Hr Hs Hf He

variable [BootWindow]

private theorem doublewords (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    {pc pf : Addr} {r t : RegMap} {xs ys : Block.Slots} {code : Switch.Code}
    (h : (executor cpu c hc).Proves pc ⟨r, xs⟩ code pf ⟨t, ys⟩) (f e : BitVec 32) :
    path (GF := GF) cpu c pc (state cpu r xs f e) code pf (state cpu t ys f e) :=
  (show path (GF := GF) cpu c pc (Block.State.own cpu ⟨r, xs⟩) code pf
    (Block.State.own cpu ⟨t, ys⟩) from h).frame _

theorem chain (blob : Addr) (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (w save g : WordArray) (s0 s1 : Addr) :
    path (GF := GF) cpu c KA.fdtOnce
      (state cpu (copyRegs r w) (frameSlots blob save (initialOuter s0 s1) w g) 0 0)
      chainRows (rv_pc% KA.infoSlow [49])
      (state cpu (exitRegs blob r w) (frameSlots blob (saved r) (outer r) w w) 2 1) := by
  let m0 := frameSlots blob save (initialOuter s0 s1) w g
  let m1 := frameSlots blob (firstSaved save) (firstOuter r) w g
  let m2 := frameSlots blob (firstSaved save) (firstOuter r) w w
  let m3 := frameSlots blob (saved r) (outer r) w w
  have h₁ := first (fastPath cpu c hc r w) m0 0
  have h₂ := doublewords cpu c hc (checkEnter cpu c hc blob r w save g s0 s1) 0 0
  have h₃ := first (fdtAcquire cpu c hc (enterRegs r w) rfl rfl rfl) m1 0
  have h₄ := doublewords cpu c hc (checkPublish cpu c hc blob r w save g) 1 0
  have h₅ := first (releasePath cpu c hc r w) m2 0
  have h₆ := doublewords cpu c hc (checkLeave cpu c hc blob r w save) 2 0
  have h₇ := second (fast2Path cpu c hc r w) m2 2
  have h₈ := doublewords cpu c hc (checkEnter2 cpu c hc blob r w save) 2 0
  have h₉ := second (earlyAcquire cpu c hc (enter2Regs blob r w) rfl rfl rfl) m3 2
  have h₁₀ := doublewords cpu c hc (checkExit cpu c hc blob r w) 2 1
  have h := (((h₁.append h₂).append h₃).append h₄).append h₅
  exact ((((h.append h₆).append h₇).append h₈).append h₉).append h₁₀

end M0.Rust.PostFdt
