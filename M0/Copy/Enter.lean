import M0.Copy.Step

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

def adjusted (r : RegMap) : RegMap := (r.set 6 entry).set 2 (r.get 2 - 16)

def aligned (r : RegMap) : RegMap := ((adjusted r).set 13 0).set 14 (r.get 10)

def ready (r : RegMap) : RegMap :=
  ((adjusted r).set 15 (r.get 12)).set 13 (r.get 10 + r.get 12)

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)

include hc

theorem enter (hsize : 16 ≤ (r.get 12).toNat) (hd : (r.get 10).toNat % 8 = 0) :
    path (GF := GF) cpu c entry (gprFile cpu r)
      beginRows 0xffffffff8027856c (gprFile cpu (aligned r)) := by
  let r1 := r.set 6 entry
  let r2 := adjusted r
  let r3 := r2.set 13 16
  let r4 := r2.set 13 (0 - r.get 10)
  let r5 := r2.set 13 0
  have h1 := execSpecF_auipc (GF := GF) cpu (DFrac.own 1) c entry 0xffffffff80278aa2
    0 6 (by decide) r
  have ht := execSpecF_tail (GF := GF) cpu (DFrac.own 1) c false hc.hok.1 0xffffffff80278aa2
    0xffffffff80278aa6 0xaa2#12 6 r1
  rw [show r1.get 6 = entry by rfl,
    show jumpPc (entry + BitVec.signExtend 64 0xaa2#12) = 0xffffffff80278540 by decide +kernel] at ht
  have h2 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c 0xffffffff80278540
    0xffffffff80278542 0xff0#12 2 2 (by decide) r1
  rw [show r1.get 2 = r.get 2 by rfl, show BitVec.signExtend 64 0xff0#12 = -16 by decide,
    ← BitVec.sub_eq_add_neg] at h2
  have h3 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c 0xffffffff80278542
    0xffffffff80278544 16#12 13 0 (by decide) r2
  have hb := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c 0xffffffff80278544
    0xffffffff80278548 0x7a#13 12 13 (by decide) .BLTU r3 (by decide +kernel)
  have hlt : bcond .BLTU (r3.get 12) (r3.get 13) = false := by
    change (r.get 12).ult 16#64 = false
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
    omega
  rw [hlt, ite_eq_right (by decide)] at hb
  have h4 := execSpecF_sub (GF := GF) cpu (DFrac.own 1) c 0xffffffff80278548
    0xffffffff8027854c 13 0 10 (by decide) r3
  rw [show r3.get 0 = 0 by rfl, show r3.get 10 = r.get 10 by rfl,
    show r3.set 13 (0 - r.get 10) = r4 by exact RegMap.set_set_same ..] at h4
  have h5 := execSpecF_andi (GF := GF) cpu (DFrac.own 1) c 0xffffffff8027854c
    0xffffffff8027854e 7#12 13 13 (by decide) r4
  rw [show r4.get 13 = 0 - r.get 10 by rfl, show BitVec.signExtend 64 7#12 = 7 by decide,
    negBits hd, show r4.set 13 0 = r5 by exact RegMap.set_set_same ..] at h5
  have h6 := execSpecF_add (GF := GF) cpu (DFrac.own 1) c 0xffffffff8027854e
    0xffffffff80278552 14 10 13 (by decide) r5
  rw [show r5.get 10 = r.get 10 by rfl, show r5.get 13 = 0#64 by rfl, BitVec.add_zero] at h6
  have he := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c 0xffffffff80278552
    0xffffffff80278556 0x1a#13 10 14 (by decide) .BGEU (aligned r) (by decide +kernel)
  have hge : bcond .BGEU ((aligned r).get 10) ((aligned r).get 14) = true := by
    change bcond .BGEU (r.get 10) (r.get 10) = true
    simp [bcond, BitVec.ult]
  rw [hge, ite_eq_left rfl] at he
  unfold beginRows
  refine step (pc' := 0xffffffff80278aa2) (P' := gprFile cpu r1) hc (h1.frameL _) ?_
  refine step (pc' := 0xffffffff80278540) hc (ht.frameL _) ?_
  refine step (pc' := 0xffffffff80278542) (P' := gprFile cpu r2) hc (h2.frameL _) ?_
  refine step (pc' := 0xffffffff80278544) (P' := gprFile cpu r3) hc (h3.frameL _) ?_
  refine step (pc' := 0xffffffff80278548) hc (hb.frameL _) ?_
  refine step (pc' := 0xffffffff8027854c) hc (h4.frameL _) ?_
  refine step (pc' := 0xffffffff8027854e) hc (h5.frameL _) ?_
  refine step (pc' := 0xffffffff80278552) (P' := gprFile cpu (aligned r)) hc (h6.frameL _) ?_
  exact step hc (he.frameL _) (done cpu _ _ _)

end M0.Copy
