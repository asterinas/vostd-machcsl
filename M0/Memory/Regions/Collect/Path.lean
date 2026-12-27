import M0.Memory.Regions.Collect.Certificate
import M0.Memory.Regions.Collect.Coverage

/-! Borrow the physical word written by the Bare prefix and return it
unchanged after the final two reservation records have been constructed. -/
namespace M0.Regions.Collect
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

omit [MachGS hlc GF] [CurCtx] in
private theorem insert (R L D G S M O : IProp GF) :
    (R ∗ L ∗ D ∗ G ∗ S ∗ M) ∗ O ⊣⊢ iprop(R ∗ L ∗ D ∗ G ∗ S ∗ O ∗ M) := by
  constructor
  · iintro ⟨⟨Hr, Hl, Hd, Hg, Hs, Hm⟩, Ho⟩; iframe Hr Hl Hd Hg Hs Ho Hm
  · iintro ⟨Hr, Hl, Hd, Hg, Hs, Ho, Hm⟩; iframe Hr Hl Hd Hg Hs Hm Ho

def offsetWord : IProp GF :=
  bytesPointsTo (KA.highPA KA.loadedOffset) 8 (DFrac.own 1) 0xffffffff00000000

theorem withOffset (cpu : CPU) (r : RegMap) (lo dst gap src ro dt : Bytes) :
    iprop(State.own (GF := GF) cpu ⟨r, Dram.mem lo dst gap src ro dt⟩ ∗ offsetWord) ⊣⊢
      State.own cpu ⟨r, mem lo dst gap src ro dt⟩ := by
  have ho : offsetWord (GF := GF) = offsetSlot.own := by
    unfold offsetWord offsetSlot Span.own
    rw [KA.valid.offset_eq]
    rfl
  rw [ho]
  exact insert (GF := GF) (gprFile cpu r) (block deep 0x6d18 lo) (block (phys destination) 0x3000 dst)
    (block Search.gapPA 0xf0 gap) (block (phys source) 0x3000 src) (owns (sharedMem ro dt)) offsetSlot.own

def complete (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (lo dst gap src : Bytes), ⌜recorded r dst gap ∧ bootGP r⌝ ∗
    State.own cpu ⟨r, Dram.mem lo dst gap src ro dt⟩

theorem release (cpu : CPU) (ro dt : Bytes) :
    result (GF := GF) cpu ro dt ⊢ complete cpu ro dt ∗ offsetWord := by
  unfold result complete
  iintro ⟨%r, %lo, %dst, %gap, %src, %hr, H⟩
  icases (withOffset cpu r lo dst gap src ro dt).2 $$ H with ⟨H, Ho⟩
  iframe Ho
  iexists r, lo, dst, gap, src
  iframe H
  ipureintro
  exact hr

theorem collect (cpu : CPU) {c : MConf} (hk : Config (GF := GF) c)
    (ro dt : Bytes) (hi : inputOK ro dt = true) :
    path (GF := GF) cpu c Reserved.cut9.pc iprop(Reserved.result cpu ro dt ∗ offsetWord)
      allRows KA.normalizeRegions iprop(complete cpu ro dt ∗ offsetWord) := by
  intro img ho
  unfold Reserved.result resumeAt
  iintro ⟨Hw, Hc, Hclk, Hp, Ht, ⟨Hs, Ho⟩, HΦ⟩
  icases Hs with ⟨%r, %lo, %dst, %gap, %src, %hr, Hs⟩
  have ht := certificate r lo dst gap src ro dt
  rw [start_eq _ _ _ _ _ _ _ hr.1.1 hr.1.2 hi, (project_eq ro dt hi).1, (project_eq ro dt hi).2] at ht
  have he := (path_subset (observe_boot cpu hk ht hr.2
    (keeps_replay (table := table) (by decide +kernel) indices)
    (sound cpu ro dt)) covered).consequence (withOffset cpu r lo dst gap src ro dt).1
      (release cpu ro dt) img ho
  unfold resumeAt at he
  iapply he
  iframe Hw Hc Hclk Hp Ht Hs Ho HΦ

end M0.Regions.Collect
