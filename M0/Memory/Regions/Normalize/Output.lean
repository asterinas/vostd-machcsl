import M0.Memory.Regions.Normalize.Restore
import M0.Memory.Regions.Normalize.Table

/-! Return the 0x3008-byte region array inside the caller's EarlyBootInfo.
Reassemble the enclosing object without changing its other fields. -/
namespace M0.Regions.Normalize
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def infoBase := KA.stackTop - 0x3180
def info (up xs : Bytes) := cat 0x38 (slice up 0x78) (cat 0x3008 xs (slice up 0x30b8))

def describes (vs : Bytes) := encodes (slice vs 0x38) expected

theorem described (up xs : Bytes) (h : encodes xs expected) : describes (info up xs) := by
  apply transfer h
  intro i hi
  simp only [info, slice, cat, ite_eq_right (show ¬ 0x38 + i < 0x38 by omega),
    Nat.add_sub_cancel_left, ite_eq_left hi]

theorem survives (r : RegMap) (vs : Bytes) (h : describes vs) :
    describes (Publish.fields r vs) := by
  apply transfer h
  intro i hi
  exact (Publish.payload r vs (0x38 + i) (by omega) (by omega)).symm

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def other (up : Bytes) : IProp GF := iprop%
  block infoBase 0x38 (slice up 0x78) ∗
  block (phys Collect.output + 0x3008) 0x30 (slice up 0x30b8)

def upperTail (up : Bytes) : IProp GF :=
  block (KA.stackTop - 0x110) 0x38 (slice up 0x30e8)

theorem openTop (up : Bytes) :
    block Restore.top 0x3120 up ⊢@{IProp GF}
      block Restore.top 0x78 up ∗ block (phys Collect.output) 0x3008 (slice up 0xb0) ∗
      other up ∗ upperTail up := by
  have h1 := (block_split (GF := GF) Restore.top 0x78 0x30a8 up).1
  have h2 := (block_split (GF := GF) infoBase 0x38 0x3070 (slice up 0x78)).1
  have h3 := (block_split (GF := GF) (phys Collect.output) 0x3008 0x68 (slice up 0xb0)).1
  have h4 := (block_split (GF := GF) (phys Collect.output + 0x3008) 0x30 0x38
    (slice up 0x30b8)).1
  have h : block Restore.top 0x3120 up ⊢@{IProp GF}
      block Restore.top 0x78 up ∗ block infoBase 0x38 (slice up 0x78) ∗
      block (phys Collect.output) 0x3008 (slice up 0xb0) ∗
      block (phys Collect.output + 0x3008) 0x30 (slice up 0x30b8) ∗ upperTail up := by
    simp only [slice, ← Nat.add_assoc, Nat.reduceAdd] at h2 h3 h4
    exact h1.trans (sep_mono_right (h2.trans (sep_mono_right (h3.trans (sep_mono_right h4)))))
  refine h.trans ?_
  unfold other
  iintro ⟨Ha,Hb,Hc,Hd,He⟩
  iframe Ha Hc Hb Hd He

theorem closeTop (up xs : Bytes) :
    block (phys Collect.output) 0x3008 xs ∗ other up ⊢@{IProp GF}
      block infoBase Copy.infoSize (info up xs) := by
  have h := (block_cat (GF := GF) infoBase 0x38 0x3038 (slice up 0x78)
    (cat 0x3008 xs (slice up 0x30b8))).2
  refine BI.Entails.trans ?_ h
  have j := (block_cat (GF := GF) (phys Collect.output) 0x3008 0x30 xs (slice up 0x30b8)).2
  refine BI.Entails.trans ?_ (sep_mono_right j)
  unfold other
  iintro ⟨Hx,Ha,Hb⟩
  iframe Ha Hx Hb

def returned (cpu : CPU) : IProp GF := iprop%
  ∃ (r : RegMap) (vs : Bytes), ⌜Publish.ready r ∧ describes vs ∧ bootGP r⌝ ∗
    gprFile cpu r ∗ block infoBase Copy.infoSize vs

def retired : IProp GF := iprop%
  ∃ (save up gap bufBytes dst xs : Bytes), Restore.ownsFrames save up ∗ upperTail up ∗
    block Search.gapPA 0xf0 gap ∗ block (phys buf) 0x3000 bufBytes ∗
    block (phys destination) 0x3000 dst ∗ block (phys tmp) 0x3008 xs

end M0.Regions.Normalize
