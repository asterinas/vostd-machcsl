import M0.Memory.Regions.Stack

/-! Connect the parser prologue to the record loop and memcpy. The lower
stack is an additional precondition, independent of the original bytes. -/
namespace M0.Regions
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def initRows := frameRows ++ bufferRows

theorem init_count : frameRows.length = 27 ∧ loopRows.length = 5 ∧
    invokeRows.length = 9 ∧ initRows.length = 70 := by decide +kernel

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def afterCopy (cpu : CPU) (ro dt : Bytes) : IProp GF := iprop%
  ∃ (r : RegMap) (lo hi : Bytes), ⌜ready r ∧ bootGP r⌝ ∗
    copiedState cpu (finished (frameRegs r) (oldSrc (cat 0xc000 lo (saved r hi))))
      (cat 0xc000 lo (saved r hi)) ro dt

private theorem joinSlices (P Q : IProp GF) (a : Addr) (n m : Nat) (lo hi : Bytes) :
    (P ∗ block (a + BitVec.ofNat 64 n) m hi ∗ Q) ∗ block a n lo ⊢
      P ∗ block a (n + m) (cat n lo hi) ∗ Q := by
  have he := (block_cat (GF := GF) a n m lo hi).2
  refine BI.Entails.trans ?_ (sep_mono_right (sep_mono he .rfl))
  iintro ⟨⟨Hr, Hu, Hm⟩, Hl⟩
  iframe Hr Hl Hu Hm

theorem extend (cpu : CPU) (r : RegMap) (lo hi ro dt : Bytes) :
    State.own cpu ⟨r, startMem hi ro dt⟩ ∗ block deep 0xc000 lo ⊢@{IProp GF}
      State.own cpu ⟨r, deepMem (cat 0xc000 lo hi) ro dt⟩ := by
  have he := joinSlices (GF := GF) (gprFile cpu r) (owns (sharedMem ro dt)) deep 0xc000 0x3f28 lo hi
  rw [show deep + BitVec.ofNat 64 0xc000 = KA.stackTop - 0x4000 by decide +kernel,
      show (0xc000 + 0x3f28 : Nat) = size by decide] at he
  exact he

theorem initPath (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (lo ro dt : Bytes) :
    path (GF := GF) cpu c entry iprop(initial cpu ro dt ∗ block deep 0xc000 lo)
      initRows returnPC (afterCopy cpu ro dt) := by
  refine ((enter cpu hc ro dt).frame _).append ?_
  intro img ho
  unfold resumeAt framed afterCopy
  iintro ⟨Hw, Hc, Hclk, Hp, Ht, ⟨H, Hl⟩, HΦ⟩
  icases H with ⟨%r, %stack, %hr, Hs⟩
  have he := ((fillStack cpu hc r (cat 0xc000 lo (saved r stack)) ro dt).consequence
    (extend cpu (frameRegs r) lo (saved r stack) ro dt) .rfl) img ho
  unfold resumeAt at he
  iapply he
  iframe Hw Hc Hclk Hp Ht Hs Hl
  iintro Hc Hclk Hp Ht Hs
  iapply HΦ $$ Hc Hclk Hp Ht
  iexists r, lo, stack
  iframe Hs
  ipureintro
  exact hr

end M0.Regions
