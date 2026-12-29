import M0.Memory.Copy.Link

/-! The EarlyBootInfo call site of the checked memcpy implementation. -/

namespace M0.Copy
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped M0.Early

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)

include hc

def infoDst : Addr := KA.earlyInfo
def infoSrc : Addr := (KA.sp - 0x3180)
def infoSize : Nat := 0x3070
def infoRet : Addr := (rv_pc% KA.infoSlow [121])

/-- The call made while constructing EarlyBootInfo copies 1550 words. -/
theorem info (r : RegMap) (xs ys : Bytes)
    (h1 : r.get 1 = infoRet) (h10 : r.get 10 = infoDst)
    (h11 : r.get 11 = infoSrc) (h12 : r.get 12 = 0x3070) :
    path (GF := GF) cpu c entry
      iprop(gprFile cpu r ∗ block (KA.stackTop - 0x3180) infoSize xs ∗ block (KA.highPA KA.earlyInfo) infoSize ys)
      rows infoRet
      iprop(gprFile cpu (returned r (read xs (infoSize - 8) 8)) ∗
        block (KA.stackTop - 0x3180) infoSize xs ∗ block (KA.highPA KA.earlyInfo) infoSize xs) := by
  have hm := memcpy cpu hc r infoDst infoSrc 0x3070 xs ys h10 h11 h12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [h1] at hm
  exact hm

end M0.Copy
