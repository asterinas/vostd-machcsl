import M0.Memory.Copy.Exit
import M0.Memory.Copy.Loop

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

theorem memcpy_at {l : KernelLayout} (loc : Placement l) : MemcpyAt (GF := GF) l cpu c := by
  intro r d s len xs ys h10 h11 h12 hd hs hsize hn
  subst d s len
  have hpos : (r.get 10).toNat < (r.get 10 + r.get 12).toNat := by
    rw [hd.endpoint]; omega
  have hi := (enter cpu hc r loc hsize hd.aligned).append (align cpu hc r loc hs.aligned hn hpos)
  let n := (r.get 12).toNat / 8 - 1
  have he : 8 + 8 * n = (r.get 12).toNat := by unfold n; omega
  have hm := loop cpu hc (ready l r) loc n (r.get 10) (r.get 11) (r.get 11 + r.get 12) (r.get 17)
    xs ys (by rw [he]; exact hd) (by rw [he]; exact hs)
    (by rw [he]; exact hd.endpoint.symm) (by rw [he]; exact hs.endpoint.symm)
  rw [he, show 8 * n = (r.get 12).toNat - 8 by omega] at hm
  have hl := leave cpu hc r loc (read xs ((r.get 12).toNat - 8) 8) hn
  exact ((hi.frame _).append hm).append (hl.frame _)

theorem memcpy_proof : Memcpy (GF := GF) cpu c := memcpy_at cpu hc here

end M0.Copy
