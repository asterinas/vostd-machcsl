import M0.Code.Advance
import M0.Memory.Regions.Normalize.Output

/-! Copy the checked array into the Rust return slot. The source and
destination are disjoint and the two epilogues preserve the output. -/
namespace M0.Regions.Normalize
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def copied (r : RegMap) (xs : Bytes) := Copy.returned r (read xs 0x3000 8)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def arrays (xs ys : Bytes) : IProp GF :=
  iprop(block (phys tmp) 0x3008 xs ∗ block (phys Collect.output) 0x3008 ys)

theorem copyOut (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs ys : Bytes) (hr : Merge.ready r) :
    path (GF := GF) cpu c Copy.entry iprop(gprFile cpu r ∗ arrays xs ys)
      Copy.rows afterMerge iprop(gprFile cpu (copied r xs) ∗ arrays xs xs) := by
  obtain ⟨hf,_,hd,hs,hn⟩ := hr
  have h := Copy.memcpy cpu hc r Collect.output tmp 0x3008 xs ys hd hs hn
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hf, show jumpPc afterMerge = afterMerge by decide +kernel] at h
  exact h

def returnRows := Copy.rows ++ Restore.rows

theorem returnPath (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r old : RegMap) (xs save lo hi : Bytes) (hr : Merge.ready r)
    (ho : ready old) (hs : read save 0x40 8 = (rv_next% entry [370])) :
    let up := Restore.upper old lo hi
    let fr := Restore.ownsFrames (GF := GF) save up
    let u := Restore.state (copied r xs) old save lo hi
    path cpu c Copy.entry iprop((gprFile cpu r ∗ arrays xs (slice up 0xb0)) ∗ fr) returnRows
      Publish.start iprop((gprFile cpu (Restore.restored u) ∗ fr) ∗ arrays xs xs) := by
  dsimp only
  refine ((copyOut cpu hc r xs _ hr).frame _).append ?_
  have hsp : (copied r xs).get 2 = sp := hr.2.1
  have h := Restore.restore cpu hc (copied r xs) old save lo hi hsp ho hs
  refine (h.frame _).consequence ?_ .rfl
  iintro ⟨⟨Hr,Ha⟩,Hf⟩
  iframe Hr Hf Ha

theorem last (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) :
    path (GF := GF) cpu c Copy.entry iprop((Merge.result cpu ∗ kept) ∗ Dram.savedStack)
      returnRows Publish.start iprop(returned cpu ∗ retired) := by
  intro img ho
  unfold resumeAt Merge.result kept Dram.savedStack returned retired
  unfold Merge.work State.own
  simp only [owns, Span.own]
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨⟨H1,H2⟩,H3⟩,HΦ⟩
  icases H1 with ⟨%r,%xs,%dst,%hr,Hr,Hx,Hd,_⟩
  obtain ⟨hgp,hr⟩ := hr
  icases H2 with ⟨%save,%gap,%bufBytes,%hs,Hs,Hg,Hb⟩
  icases H3 with ⟨%old,%lo,%hi,%hold,Hup⟩
  let up := Restore.upper old lo hi
  have op : block (phys source + 0x3000) 0x3120 (slice (cat 0xc000 lo (saved old hi)) 0xce08)
      ⊢@{IProp GF} block Restore.top 0x78 up ∗ block (phys Collect.output) 0x3008 (slice up 0xb0) ∗
        other up ∗ upperTail up := openTop up
  icases op $$ Hup with ⟨Hu,Hy,Ho,Htail⟩
  have he := returnPath cpu hc r old xs save lo hi hr.1 hold hs img ho
  unfold resumeAt arrays Restore.ownsFrames at he
  iapply he
  iframe Hw Hc Hclk Hp Ht Hr Hx Hy Hs Hu
  iintro Hc Hclk Hp Ht ⟨⟨Hr,Hs,Hu⟩,Hx,Hy⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  isplitl [Hr Hy Ho]
  · iexists Restore.restored (Restore.state (copied r xs) old save lo hi), info up xs
    iframe Hr
    isplit
    · ipureintro
      have he := Restore.execute (copied r xs) old save lo hi hr.1.2.1 hold hs
      exact ⟨he.2, described up xs hr.2, (run_preserves (k := 3) (by decide +kernel) he.1).trans hgp⟩
    iapply closeTop up xs
    iframe Hy Ho
  iexists save, up, gap, bufBytes, dst, xs
  unfold Restore.ownsFrames
  iframe Hs Hu Htail Hg Hb Hd Hx

def runRows := bodyRows ++ returnRows

theorem normalize (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (ro dt : Bytes) :
    path (GF := GF) cpu c base iprop(Collect.complete cpu ro dt ∗ Dram.savedStack)
      runRows Publish.start iprop((returned cpu ∗ retired) ∗ spare ro dt) := by
  refine ((body cpu hc ro dt).frame _).append (((last cpu hc).frame _).consequence ?_ .rfl)
  iintro ⟨⟨H,Hs⟩,Hf⟩
  iframe H Hf Hs

end M0.Regions.Normalize
