import M0.Memory.Regions.Certificate
import M0.Memory.Regions.Init

/-! Use the validated FDT search with the copy postcondition. The array
and saved registers are framed through the entire iterator construction. -/
namespace M0.Regions.Search
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

def availableRows := ((chosenRows ++ (Args.extraRows ++ Regions.rows)) ++ initRows) ++ extraRows

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def untouched (xs : Bytes) : IProp GF := iprop%
  block (phys destination) 0x3000 (Fill.filled (oldSrc xs)) ∗
    block (phys source + 0x3000) 0x3120 (slice xs 0xce08)

def found (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  result cpu ro dt ∗ ∃ (r : RegMap) (lo hi : Bytes), ⌜ready r⌝ ∗
    untouched (cat 0xc000 lo (saved r hi))

omit [MachGS hlc GF] [CurCtx] in
private theorem regroup (R S D L G T M : IProp GF) :
    (R ∗ S ∗ D) ∗ (L ∗ G ∗ T) ∗ M ⊢ (R ∗ L ∗ G ∗ S ∗ M) ∗ D ∗ T := by
  iintro ⟨⟨Hr, Hs, Hd⟩, ⟨Hl, Hg, Ht⟩, Hm⟩
  iframe Hr Hl Hg Hs Hm Hd Ht

theorem prepare (cpu : CPU) (r : RegMap) (xs ro dt : Bytes) :
    copiedState (GF := GF) cpu r xs ro dt ⊢
      State.own cpu ⟨r, work xs (slice xs 0x9d18) (Fill.filled (oldSrc xs)) ro dt⟩ ∗ untouched xs := by
  exact regroup (GF := GF) (gprFile cpu r) (block (phys source) 0x3000 (Fill.filled (oldSrc xs)))
    (block (phys destination) 0x3000 (Fill.filled (oldSrc xs))) (block deep 0x6d18 xs)
    (block gapPA 0xf0 (slice xs 0x9d18)) (block (phys source + 0x3000) 0x3120 (slice xs 0xce08))
    (owns (sharedMem ro dt))

theorem searchPath (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (ro dt : Bytes) (hi : inputOK ro dt = true) :
    path (GF := GF) cpu c returnPC (afterCopy cpu ro dt)
      availableRows iteratorPC (found cpu ro dt) := by
  unfold availableRows
  intro img hcode
  unfold afterCopy resumeAt found
  iintro ⟨Hw, Hc, Hclk, Hp, Ht, H, HΦ⟩
  icases H with ⟨%r, %low, %high, %hr, Hs⟩
  let xs := cat 0xc000 low (saved r high)
  have ht := certificate (finished (frameRegs r) (oldSrc xs)) xs (slice xs 0x9d18)
    (Fill.filled (oldSrc xs)) ro dt
  obtain ⟨hr1, hd⟩ := project_eq ro dt hi
  rw [hr1, hd, inputs_eq r (oldSrc xs) hr.1] at ht
  have he := path_subset (observe_boot cpu hc ht hr.2
    (keeps_replay (table := table) (by decide +kernel) indices)
    (observe_sound cpu ro dt)) (covered (rest := Regions.rows) (more := initRows)) img hcode
  unfold resumeAt at he
  icases (prepare cpu _ xs ro dt) $$ Hs with ⟨Hs, Hrest⟩
  iapply he
  iframe Hw Hc Hclk Hp Ht Hs
  iintro Hc Hclk Hp Ht Hs
  iapply HΦ $$ Hc Hclk Hp Ht
  iframe Hs
  iexists r, low, high
  isplit
  · ipureintro; exact hr.1
  iexact Hrest

end M0.Regions.Search
