import M0.Memory.Regions.Copy
import M0.Runtime.Early.EarlySlices

/-! Extend the previously owned stack downwards. Neither the saved
registers above the two arrays nor the gap between them is overwritten. -/
namespace M0.Regions
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

def deep : Addr := KA.stackTop - 0x10000
def size : Nat := 0xff28
def oldDst (xs : Bytes) := slice xs 0x6d18
def oldSrc (xs : Bytes) := slice xs 0x9e08

def pack (xs dst src : Bytes) :=
  cat 0x6d18 xs (cat 0x3000 dst (cat 0xf0 (slice xs 0x9d18)
    (cat 0x3000 src (slice xs 0xce08))))

theorem unpack (xs : Bytes) : pack xs (oldDst xs) (oldSrc xs) = xs := by
  unfold pack oldDst oldSrc
  rw [show slice xs 0xce08 = slice (slice xs 0x9e08) 0x3000 by rw [slice_slice],
    cat_slice, show slice xs 0x9e08 = slice (slice xs 0x9d18) 0xf0 by rw [slice_slice],
    cat_slice, show slice xs 0x9d18 = slice (slice xs 0x6d18) 0x3000 by rw [slice_slice],
    cat_slice, cat_slice]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

omit [MachGS hlc GF] [CurCtx] in
private theorem under {P Q R : IProp GF} (h : Q ⊣⊢ R) :
    iprop(P ∗ Q) ⊣⊢ iprop(P ∗ R) :=
  ⟨sep_mono_right h.1, sep_mono_right h.2⟩

theorem pieces (xs dst src : Bytes) :
    block (GF := GF) deep size (pack xs dst src) ⊣⊢
      iprop(block deep 0x6d18 xs ∗ block (phys destination) 0x3000 dst ∗
        block (phys destination + 0x3000) 0xf0 (slice xs 0x9d18) ∗
        block (phys source) 0x3000 src ∗ block (phys source + 0x3000) 0x3120 (slice xs 0xce08)) := by
  unfold pack
  exact (block_cat deep 0x6d18 0x9210 xs _).trans (under
    ((block_cat (phys destination) 0x3000 0x6210 dst _).trans (under
      ((block_cat (phys destination + 0x3000) 0xf0 0x6120 _ _).trans (under
        (block_cat (phys source) 0x3000 0x3120 src _))))))

def padding (xs : Bytes) : IProp GF := iprop%
  block deep 0x6d18 xs ∗ block (phys destination + 0x3000) 0xf0 (slice xs 0x9d18) ∗
    block (phys source + 0x3000) 0x3120 (slice xs 0xce08)

def deepMem (xs ro dt : Bytes) : Memory := ⟨deep, size, xs⟩ :: sharedMem ro dt

/-- Both copies refer to the same byte function. Keep the remaining stack
slices separate for later calls, which borrow only their own scratch space. -/
def copiedState (cpu : CPU) (q : RegMap) (xs ro dt : Bytes) : IProp GF := iprop%
  (gprFile cpu q ∗ block (phys source) 0x3000 (Fill.filled (oldSrc xs)) ∗
    block (phys destination) 0x3000 (Fill.filled (oldSrc xs))) ∗
    padding xs ∗ owns (sharedMem ro dt)

theorem fillStack (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs ro dt : Bytes) :
    path (GF := GF) cpu c fillPC (State.own cpu ⟨frameRegs r, deepMem xs ro dt⟩)
      bufferRows returnPC (copiedState cpu (finished (frameRegs r) (oldSrc xs)) xs ro dt) := by
  have h := (buffers cpu hc (frameRegs r) (oldSrc xs) (oldDst xs) rfl rfl rfl).frame
    iprop(padding (GF := GF) xs ∗ owns (sharedMem ro dt))
  refine h.consequence ?_ .rfl
  · change iprop(gprFile cpu (frameRegs r) ∗ block deep size xs ∗ owns (sharedMem ro dt)) ⊢ _
    iintro ⟨Hr, Hs, Hm⟩
    have he := (pieces (GF := GF) xs (oldDst xs) (oldSrc xs)).1
    rw [unpack] at he
    icases he $$ Hs with ⟨Ha, Hd, Hb, Hs, Hc⟩
    unfold padding
    iframe Hr Hs Hd Ha Hb Hc Hm

end M0.Regions
