import M0.Code.Advance
import M0.Memory.Regions.Normalize.Buffers
import M0.Memory.Regions.Collect.Path

/-! Carve both temporary arrays and the callee-save slots out of the
owned lower stack. The count word is outside the first memcpy. -/
namespace M0.Regions.Normalize
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def spare (ro dt : Bytes) : IProp GF := iprop%
  ∃ (low src : Bytes), block deep 0xcb0 low ∗ block (phys source) 0x3000 src ∗ owns (sharedMem ro dt)

def scratch : IProp GF := iprop%
  ∃ (xs ys n : Bytes), block (phys buf) 0x3000 xs ∗ block (phys tmp) 0x3000 ys ∗
    block (phys tmp + 0x3000) 8 n

def saveSlots (lo : Bytes) :=
  slice (slice (slice (slice lo 0xcb0) 0x3000) 8) 0x3000

private theorem divide (lo : Bytes) :
    block deep 0x6d18 lo ⊢@{IProp GF}
      block deep 0xcb0 lo ∗ scratch ∗ block (phys bound) 0x60 (saveSlots lo) := by
  let ys := slice lo 0xcb0
  let n := slice ys 0x3000
  let xs := slice n 8
  have h := (block_split (GF := GF) deep 0xcb0 0x6068 lo).1.trans
    (sep_mono_right ((block_split (phys tmp) 0x3000 0x3068 ys).1.trans
      (sep_mono_right ((block_split (phys tmp + 0x3000) 8 0x3060 n).1.trans
        (sep_mono_right (block_split (phys buf) 0x3000 0x60 xs).1)))))
  rw [show phys buf + BitVec.ofNat 64 0x3000 = phys bound by decide +kernel] at h
  refine h.trans ?_
  iintro ⟨Hl, Hy, Hn, Hx, Hs⟩
  iframe Hl
  isplitr [Hs]
  · unfold scratch
    iexists xs, ys, n
    iframe Hx Hy Hn
  rw [show saveSlots lo = (fun j => xs (0x3000 + j)) from rfl]
  iexact Hs

omit [MachGS hlc GF] [CurCtx] in
private theorem shuffle (R L S A D G B M : IProp GF) :
    R ∗ (L ∗ S ∗ A) ∗ D ∗ G ∗ B ∗ M ⊢ (R ∗ A ∗ D ∗ G ∗ emp) ∗ S ∗ L ∗ B ∗ M := by
  iintro ⟨Hr, ⟨Hl,Hs,Ha⟩, Hd,Hg,Hb,Hm⟩
  iframe Hr Ha Hd Hg Hs Hl Hb Hm

theorem prepare (cpu : CPU) (r : RegMap) (lo dst gap src ro dt : Bytes) :
    State.own cpu ⟨r, Dram.mem lo dst gap src ro dt⟩ ⊢@{IProp GF}
      State.own cpu ⟨r, Align.work (saveSlots lo) dst gap⟩ ∗ scratch ∗ spare ro dt := by
  have h := shuffle (GF := GF) (gprFile cpu r) (block deep 0xcb0 lo)
    scratch (block (phys bound) 0x60 (saveSlots lo)) (block (phys destination) 0x3000 dst)
    (block Search.gapPA 0xf0 gap) (block (phys source) 0x3000 src) (owns (sharedMem ro dt))
  refine (sep_mono_right (sep_mono (divide lo) .rfl)).trans (h.trans ?_)
  refine sep_mono_right (sep_mono_right ?_)
  unfold spare
  iintro H
  iexists lo, src
  iexact H

theorem first (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (ro dt : Bytes) :
    path (GF := GF) cpu c base (Collect.complete cpu ro dt) Align.rows (rv_next% base [114])
      iprop(Align.aligned cpu ∗ scratch ∗ spare ro dt) := by
  intro img ho
  unfold Collect.complete resumeAt
  iintro ⟨Hw, Hc, Hclk, Hp, Ht, ⟨%r, %lo, %dst, %gap, %src, %hr, H⟩, HΦ⟩
  have he := (((Align.align cpu hc r (saveSlots lo) dst gap hr).frame _).consequence
    (prepare cpu r lo dst gap src ro dt) .rfl) img ho
  unfold resumeAt at he
  iapply he
  iframe Hw Hc Hclk Hp Ht H HΦ

end M0.Regions.Normalize
