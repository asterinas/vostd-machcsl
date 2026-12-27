import M0.Memory.Copy.Proof

/-! Export the proved interface and its path rule to callers. -/

namespace M0.Copy
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

include hc

theorem linked : Memcpy (GF := GF) cpu c := memcpy_proof cpu hc

theorem memcpy (r : RegMap) (d s len : Addr) (xs ys : Bytes)
    (h10 : r.get 10 = d) (h11 : r.get 11 = s) (h12 : r.get 12 = len)
    (hd : Range d len.toNat) (hs : Range s len.toNat)
    (hsize : 16 ≤ len.toNat) (hn : len.toNat % 8 = 0) :
    path (GF := GF) cpu c entry
      iprop(gprFile cpu r ∗ block (phys s) len.toNat xs ∗ block (phys d) len.toNat ys)
      rows (jumpPc (r.get 1))
      iprop(gprFile cpu (returned r (read xs (len.toNat - 8) 8)) ∗
        block (phys s) len.toNat xs ∗ block (phys d) len.toNat xs) := by
  exact linked cpu hc r d s len xs ys h10 h11 h12 hd hs hsize hn

end M0.Copy
