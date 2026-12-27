import M0.Memory.Copy.Step

/-! The memcpy tail call, length guard, and alignment checks. All three
arguments are symbolic. The proof follows the large, aligned branch. -/

namespace M0.Copy
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem lowBits {x : Addr} (ha : x.toNat % 8 = 0) : x &&& 7 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod x.toNat 3).trans ha

theorem highBits {x : Addr} (ha : x.toNat % 8 = 0) : x &&& 0xfffffffffffffff8 = x := by
  have he : (x &&& 0xfffffffffffffff8) ||| (x &&& 7) = x := by
    rw [← BitVec.and_or_distrib_left]
    exact BitVec.and_allOnes
  rw [lowBits ha, BitVec.or_zero] at he
  exact he

theorem negBits {x : Addr} (ha : x.toNat % 8 = 0) : (0 - x) &&& 7 = 0 := by
  apply lowBits
  simp
  omega

def adjusted (l : KernelLayout) (r : RegMap) : RegMap := (r.set 6 (scratch l)).set 2 (r.get 2 - 16)

def aligned (l : KernelLayout) (r : RegMap) : RegMap := ((adjusted l r).set 13 0).set 14 (r.get 10)

def ready (l : KernelLayout) (r : RegMap) : RegMap :=
  ((adjusted l r).set 15 (r.get 12)).set 13 (r.get 10 + r.get 12)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)

variable {l : KernelLayout} (loc : Placement l)
include hc loc

theorem enter (hsize : 16 ≤ (r.get 12).toNat) (hd : (r.get 10).toNat % 8 = 0) :
    path (GF := GF) cpu c l.memcpy (gprFile cpu r)
      (beginAt l) (l.memcpyImpl + 0x2c) (gprFile cpu (aligned l r)) := by
  let r1 := r.set 6 (scratch l)
  let r2 := adjusted l r
  let r3 := r2.set 13 16
  let r4 := r2.set 13 (0 - r.get 10)
  let r5 := r2.set 13 0
  have h1 := execSpecF_auipc (GF := GF) cpu (DFrac.own 1) c l.memcpy (l.memcpy + 0x4)
    upper 6 (by decide) r
  have ht := execSpecF_tail (GF := GF) cpu (DFrac.own 1) c false hc.hok.1 (l.memcpy + 0x4)
    (l.memcpy + 0x8) lower 6 r1
  rw [show r1.get 6 = scratch l by rfl, loc.target] at ht
  have h2 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c l.memcpyImpl
    (l.memcpyImpl + 0x2) 0xff0#12 2 2 (by decide) r1
  rw [show r1.get 2 = r.get 2 by rfl, show BitVec.signExtend 64 0xff0#12 = -16 by decide,
    ← BitVec.sub_eq_add_neg] at h2
  have h3 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0x2)
    (l.memcpyImpl + 0x4) 16#12 13 0 (by decide) r2
  have hb := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0x4)
    (l.memcpyImpl + 0x8) 0x7a#13 12 13 (by decide) .BLTU r3 (by have := loc.body.aligned; simp; omega)
  have hlt : bcond .BLTU (r3.get 12) (r3.get 13) = false := by
    change (r.get 12).ult 16#64 = false
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
    omega
  rw [hlt, ite_eq_right (by decide)] at hb
  have h4 := execSpecF_sub (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0x8)
    (l.memcpyImpl + 0xc) 13 0 10 (by decide) r3
  rw [show r3.get 0 = 0 by rfl, show r3.get 10 = r.get 10 by rfl,
    show r3.set 13 (0 - r.get 10) = r4 by exact RegMap.set_set_same ..] at h4
  have h5 := execSpecF_andi (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0xc)
    (l.memcpyImpl + 0xe) 7#12 13 13 (by decide) r4
  rw [show r4.get 13 = 0 - r.get 10 by rfl, show BitVec.signExtend 64 7#12 = 7 by decide,
    negBits hd, show r4.set 13 0 = r5 by exact RegMap.set_set_same ..] at h5
  have h6 := execSpecF_add (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0xe)
    (l.memcpyImpl + 0x12) 14 10 13 (by decide) r5
  rw [show r5.get 10 = r.get 10 by rfl, show r5.get 13 = 0#64 by rfl, BitVec.add_zero] at h6
  have he := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0x12)
    (l.memcpyImpl + 0x16) 0x1a#13 10 14 (by decide) .BGEU (aligned l r) (by have := loc.body.aligned; simp; omega)
  have hge : bcond .BGEU ((aligned l r).get 10) ((aligned l r).get 14) = true := by
    change bcond .BGEU (r.get 10) (r.get 10) = true
    simp [bcond, BitVec.ult]
  rw [hge, ite_eq_left rfl, BitVec.add_assoc] at he
  unfold beginAt
  refine stepAt (pc' := (l.memcpy + 0x4)) (P' := gprFile cpu r1) hc (h1.frameL _) ?_
    (loc.veneer.start (by decide))
    rfl
  refine stepAt (pc' := l.memcpyImpl) hc (ht.frameL _) ?_
    (loc.veneer.atOffset 0x4 rfl (by decide))
    (by change l.memcpy + 0x4 + 4 = l.memcpy + 0x8; rw [BitVec.add_assoc]; rfl)
  refine stepAt (pc' := (l.memcpyImpl + 0x2)) (P' := gprFile cpu r2) hc (h2.frameL _) ?_
    (loc.body.start (by decide))
    rfl
  refine stepAt (pc' := (l.memcpyImpl + 0x4)) (P' := gprFile cpu r3) hc (h3.frameL _) ?_
    (loc.body.atOffset 0x2 rfl (by decide))
    (by change l.memcpyImpl + 0x2 + 2 = l.memcpyImpl + 0x4; rw [BitVec.add_assoc]; rfl)
  refine stepAt (pc' := (l.memcpyImpl + 0x8)) hc (hb.frameL _) ?_
    (loc.body.atOffset 0x4 rfl (by decide))
    (by change l.memcpyImpl + 0x4 + 4 = l.memcpyImpl + 0x8; rw [BitVec.add_assoc]; rfl)
  refine stepAt (pc' := (l.memcpyImpl + 0xc)) hc (h4.frameL _) ?_
    (loc.body.atOffset 0x8 rfl (by decide))
    (by change l.memcpyImpl + 0x8 + 4 = l.memcpyImpl + 0xc; rw [BitVec.add_assoc]; rfl)
  refine stepAt (pc' := (l.memcpyImpl + 0xe)) hc (h5.frameL _) ?_
    (loc.body.atOffset 0xc rfl (by decide))
    (by change l.memcpyImpl + 0xc + 2 = l.memcpyImpl + 0xe; rw [BitVec.add_assoc]; rfl)
  refine stepAt (pc' := (l.memcpyImpl + 0x12)) (P' := gprFile cpu (aligned l r)) hc (h6.frameL _) ?_
    (loc.body.atOffset 0xe rfl (by decide))
    (by change l.memcpyImpl + 0xe + 4 = l.memcpyImpl + 0x12; rw [BitVec.add_assoc]; rfl)
  exact stepAt hc (he.frameL _) (done cpu _ _ _)
    (loc.body.atOffset 0x12 rfl (by decide))
    (by change l.memcpyImpl + 0x12 + 4 = l.memcpyImpl + 0x16; rw [BitVec.add_assoc]; rfl)

end M0.Copy
