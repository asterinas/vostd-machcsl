import M0.Copy.Exit
import M0.Copy.Loop

/-! A complete ABI-level contract for the aligned memcpy path, including
its entry thunk and return instruction. Separation of the two blocks
ensures that the copied bytes cannot alias the input. -/

namespace M0.Copy
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem Range.endpoint {a len : Addr} (h : Range a len.toNat) :
    (a + len).toNat = a.toNat + len.toNat := by
  have := h.upper
  rw [BitVec.toNat_add]
  omega

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

include hc

theorem memcpy (r : RegMap) (d s len : Addr) (xs ys : Bytes)
    (h10 : r.get 10 = d) (h11 : r.get 11 = s) (h12 : r.get 12 = len)
    (hd : Range d len.toNat) (hs : Range s len.toNat)
    (hsize : 16 ≤ len.toNat) (hn : len.toNat % 8 = 0) :
    path (GF := GF) cpu c entry
      iprop(gprFile cpu r ∗ block (phys s) len.toNat xs ∗ block (phys d) len.toNat ys)
      rows (jumpPc (r.get 1))
      iprop(gprFile cpu (returned r (read xs (len.toNat - 8) 8)) ∗
        block (phys s) len.toNat xs ∗ block (phys d) len.toNat xs) := by
  subst d s len
  have hpos : (r.get 10).toNat < (r.get 10 + r.get 12).toNat := by
    rw [hd.endpoint]; omega
  have hi := (enter cpu hc r hsize hd.aligned).append (align cpu hc r hs.aligned hn hpos)
  let n := (r.get 12).toNat / 8 - 1
  have he : 8 + 8 * n = (r.get 12).toNat := by unfold n; omega
  have hm := loop cpu hc (ready r) n (r.get 10) (r.get 11) (r.get 11 + r.get 12) (r.get 17)
    xs ys (by rw [he]; exact hd) (by rw [he]; exact hs)
    (by rw [he]; exact hd.endpoint.symm) (by rw [he]; exact hs.endpoint.symm)
  rw [he, show 8 * n = (r.get 12).toNat - 8 by omega] at hm
  have hl := leave cpu hc r (read xs ((r.get 12).toNat - 8) 8) hn
  exact ((hi.frame _).append hm).append (hl.frame _)

def infoDst : Addr := 0xffffffff8028c540
def infoSrc : Addr := 0xffffffff80241e80
def infoSize : Nat := 0x3070
def infoRet : Addr := 0xffffffff80258d0c

/-- The call made while constructing EarlyBootInfo copies 1550 words. -/
theorem info (r : RegMap) (xs ys : Bytes)
    (h1 : r.get 1 = infoRet) (h10 : r.get 10 = infoDst)
    (h11 : r.get 11 = infoSrc) (h12 : r.get 12 = 0x3070) :
    path (GF := GF) cpu c entry
      iprop(gprFile cpu r ∗ block 0x80241e80 infoSize xs ∗ block 0x8028c540 infoSize ys)
      rows infoRet
      iprop(gprFile cpu (returned r (read xs (infoSize - 8) 8)) ∗
        block 0x80241e80 infoSize xs ∗ block 0x8028c540 infoSize xs) := by
  have hm := memcpy cpu hc r infoDst infoSrc 0x3070 xs ys h10 h11 h12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [h1] at hm
  exact hm

end M0.Copy
