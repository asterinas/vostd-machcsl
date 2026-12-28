import M0.Runtime.Init.KernelInit.Processors
import M0.Memory.Copy.Link

/-! The last doubleword copied by memcpy contains a live discriminant
and seven unconstrained bytes. Use the byte-exact copy contract and
split off the two adjacent buffers from the current stack. -/
namespace M0.KernelInit.Processors
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384


def restPA := phys dst + 0x50

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

theorem splitBuffers (xs : Bytes) :
    block (GF := GF) floor 0x30d0 xs ⊢
      block floor 0x2ee0 xs ∗ block (phys src) 0x50 (slice xs 0x2ee0) ∗
      block (phys dst) 0x50 (slice xs 0x2f30) ∗ block restPA 0x150 (slice xs 0x2f80) := by
  have h := (block_split (GF := GF) floor 0x2ee0 0x1f0 xs).1.trans
    (sep_mono_right ((block_split (phys src) 0x50 0x1a0 (slice xs 0x2ee0)).1.trans
      (sep_mono_right (block_split (phys dst) 0x50 0x150 (slice (slice xs 0x2ee0) 0x50)).1)))
  have h2 : (fun j => slice (slice xs 0x2ee0) 0x50 (0x50+j)) = slice xs 0x2f80 := by
    rw [slice_slice]
    exact slice_slice xs 0x2f30 0x50
  rw [h2, slice_slice] at h
  exact h

theorem joinBuffers (xs : Bytes) :
    block floor 0x2ee0 xs ∗ block (phys src) 0x50 (slice xs 0x2ee0) ∗
      block (phys dst) 0x50 (slice xs 0x2ee0) ∗ block restPA 0x150 (slice xs 0x2f80)
      ⊢@{IProp GF} block floor 0x30d0 (copied xs) := by
  let v := slice xs 0x2ee0
  let t := slice xs 0x2f80
  exact (sep_mono_right (sep_mono_right (block_cat (phys dst) 0x50 0x150 v t).2)).trans
    ((sep_mono_right (block_cat (phys src) 0x50 0x1a0 v (cat 0x50 v t)).2).trans
      (block_cat floor 0x2ee0 0x1f0 xs (cat 0x50 v (cat 0x50 v t))).2)

def returned (r : RegMap) (xs : Bytes) :=
  Copy.returned r (read (slice xs 0x2ee0) 72 8)

theorem transfer (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (r : RegMap) (xs : Bytes) (hr : ready r xs = true) :
    path (GF := GF) cpu c Copy.entry iprop(gprFile cpu r ∗ block floor 0x30d0 xs)
      Copy.rows resumePC iprop(gprFile cpu (returned r xs) ∗ block floor 0x30d0 (copied xs)) := by
  simp only [ready,Bool.and_eq_true,checkWord_eq,and_assoc] at hr
  obtain ⟨hra,_,_,hd,hs,hn,_⟩ := hr
  have h := Copy.memcpy cpu hc r dst src 80 (slice xs 0x2ee0) (slice xs 0x2f30)
    hd hs hn (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [hra, show jumpPc resumePC = resumePC by decide +kernel] at h
  change path (GF := GF) cpu c Copy.entry
    iprop(gprFile cpu r ∗ block (phys src) 0x50 (slice xs 0x2ee0) ∗
      block (phys dst) 0x50 (slice xs 0x2f30)) Copy.rows resumePC
    iprop(gprFile cpu (returned r xs) ∗ block (phys src) 0x50 (slice xs 0x2ee0) ∗
      block (phys dst) 0x50 (slice xs 0x2ee0)) at h
  refine (h.frame iprop(block floor 0x2ee0 xs ∗ block restPA 0x150 (slice xs 0x2f80))).consequence ?_ ?_
  · iintro ⟨Hr,Hs⟩
    icases (splitBuffers xs) $$ Hs with ⟨Ha,Hb,Hc,Hd⟩
    iframe Hr Ha Hb Hc Hd
  · iintro ⟨⟨Hr,Hb,Hc⟩,Ha,Hd⟩
    iframe Hr
    iapply joinBuffers
    iframe Ha Hb Hc Hd

end M0.KernelInit.Processors
