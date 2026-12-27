import M0.Memory.Regions.DramCertificate
import M0.Memory.Regions.Path

/-! Unframe the destination of the first record, keeping the caller's
saved registers and upper stack disjoint from this path. -/
namespace M0.Regions.Dram
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def savedStack : IProp GF := iprop%
  ∃ (r : RegMap) (lo hi : Bytes), ⌜ready r⌝ ∗
    block (phys source + 0x3000) 0x3120 (slice (cat 0xc000 lo (saved r hi)) 0xce08)

omit [MachGS hlc GF] [CurCtx] in
private theorem borrow (R L D G S M : IProp GF) :
    (R ∗ L ∗ G ∗ S ∗ M) ∗ D ⊢ R ∗ L ∗ D ∗ G ∗ S ∗ M := by
  iintro ⟨⟨Hr, Hl, Hg, Hs, Hm⟩, Hd⟩
  iframe Hr Hl Hd Hg Hs Hm

theorem accept (cpu : CPU) (r : RegMap) (lo dst gap src ro dt : Bytes) :
    State.own cpu ⟨r, Search.work lo gap src ro dt⟩ ∗ block (phys destination) 0x3000 dst ⊢@{IProp GF}
      State.own cpu ⟨r, mem lo dst gap src ro dt⟩ :=
  borrow (GF := GF) (gprFile cpu r) (block deep 0x6d18 lo) (block (phys destination) 0x3000 dst)
    (block Search.gapPA 0xf0 gap) (block (phys source) 0x3000 src) (owns (sharedMem ro dt))

theorem parse (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (ro dt : Bytes) (hd : inputOK dt = true) :
    path (GF := GF) cpu c Search.iteratorPC (Search.found cpu ro dt)
      rows endPC iprop(result cpu ro dt ∗ savedStack) := by
  intro img ho
  unfold Search.found Search.result Search.untouched resumeAt savedStack
  iintro ⟨Hw, Hc, Hclk, Hp, Ht, ⟨Hs, Hrest⟩, HΦ⟩
  icases Hs with ⟨%r, %lo, %gap, %src, %hr, Hs⟩
  icases Hrest with ⟨%q, %old, %hi, %hq, Hd, Htop⟩
  let dst := Fill.filled (oldSrc (cat 0xc000 old (saved q hi)))
  have ht := certificate r lo dst gap src ro dt
  rw [start_eq _ _ _ _ _ _ _ hr.1.1 hr.1.2 hd, project_eq _ hd] at ht
  have he := (path_subset (observe_boot cpu hc ht hr.2
    (keeps_replay (table := Sites.all) (by decide +kernel) indices)
    (sound cpu ro dt)) covered).consequence (accept cpu r lo dst gap src ro dt) .rfl img ho
  unfold resumeAt at he
  iapply he
  iframe Hw Hc Hclk Hp Ht Hs
  isplitl [Hd]
  · iexact Hd
  iintro Hc Hclk Hp Ht Hs
  iapply HΦ $$ Hc Hclk Hp Ht
  iframe Hs
  iexists q, old, hi
  iframe Htop
  ipureintro
  exact hq

end M0.Regions.Dram
