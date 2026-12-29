import M0.Code.Advance
import M0.Memory.Regions.Normalize.Stack
import M0.Runtime.Geometry.Merge

/-! Connect the alignment pass, the second initialization loop, memcpy
and the checked region merge. Keep the return address and scratch space. -/
namespace M0.Regions.Normalize
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def kept : IProp GF := iprop%
  ∃ (save gap xs : Bytes), ⌜read save 0x40 8 = (rv_next% entry [370])⌝ ∗
    block (phys bound) 0x60 save ∗ block Search.gapPA 0xf0 gap ∗
    block (phys buf) 0x3000 xs

def bridge (dst n : Bytes) : IProp GF := iprop%
  block (phys destination) 0x3000 dst ∗ block (phys tmp + 0x3000) 8 n

private theorem connect (cpu : CPU) (r : RegMap) (xs dst n : Bytes) :
    (gprFile cpu r ∗ block (phys buf) 0x3000 xs ∗ block (phys tmp) 0x3000 xs) ∗ bridge dst n
    ⊢@{IProp GF} State.own cpu ⟨r, Merge.work (cat 0x3000 xs n) dst⟩ ∗ block (phys buf) 0x3000 xs := by
  have join := (block_cat (GF := GF) (phys tmp) 0x3000 8 xs n).2
  unfold bridge Merge.work State.own
  simp only [owns, Span.own]
  iintro ⟨⟨Hr, Hs, Ht⟩, Hd, Hn⟩
  iframe Hr Hs Hd
  iapply join
  iframe Ht Hn

theorem second (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) :
    path (GF := GF) cpu c (rv_next% base [114]) iprop(Align.aligned cpu ∗ scratch)
      (bufferRows ++ Merge.rows) Copy.entry iprop(Merge.result cpu ∗ kept) := by
  intro img ho
  unfold resumeAt Align.aligned scratch kept Align.work State.own
  simp only [owns, Span.own]
  iintro ⟨Hw,Hc,Hclk,Hp,Ht,⟨H1,H2⟩,HΦ⟩
  icases H1 with ⟨%r,%save,%dst,%gap,%hr,H1⟩
  icases H2 with ⟨%xs,%ys,%n,Hx,Hy,Hn⟩
  obtain ⟨hgp,ha,hs,hd⟩ := hr
  have hb := buffers cpu hc r xs ys ha.1 ha.2.2.2.1 ha.2.2.2.2.1
  have hm := Merge.merge cpu hc (finished r xs) (cat 0x3000 (Fill.filled xs) n) dst
    (preserved r xs ha) hd hgp
  have ht := ((hb.frame (bridge dst n)).consequence .rfl
    (connect cpu _ (Fill.filled xs) dst n)).append (hm.frame _)
  specialize ht img ho
  unfold resumeAt bridge at ht
  icases H1 with ⟨Hr,Hsave,Hd,Hg,_⟩
  iapply ht
  iframe Hw Hc Hclk Hp Ht Hr Hx Hy Hd Hn
  iintro Hc Hclk Hp Ht ⟨H,Hbuf⟩
  iapply HΦ $$ Hc Hclk Hp Ht
  iframe H
  iexists save, gap, Fill.filled xs
  iframe Hsave Hg Hbuf
  ipureintro
  exact hs

def bodyRows := Align.rows ++ (bufferRows ++ Merge.rows)

theorem body (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (ro dt : Bytes) :
    path (GF := GF) cpu c base (Collect.complete cpu ro dt) bodyRows Copy.entry
      iprop((Merge.result cpu ∗ kept) ∗ spare ro dt) := by
  refine (first cpu hc ro dt).append (((second cpu hc).frame _).consequence ?_ .rfl)
  iintro ⟨Ha,Hb,Hs⟩
  iframe Ha Hb Hs

end M0.Regions.Normalize
