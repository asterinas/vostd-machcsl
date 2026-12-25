import M0.Copy.Enter

/-! Under alignment of the source, destination and length the code
reaches the doubleword loop with its bound in a3. -/

namespace M0.Copy
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private theorem finish (r : RegMap) :
    ((((aligned r).set 15 (r.get 12)).set 16 0).set 13 (r.get 10 + r.get 12)).set 16 (r.get 11) =
      pointers (ready r) (r.get 10) (r.get 11) (r.get 17) := by
  funext i
  by_cases h17 : i = 17#5
  · subst i; rfl
  by_cases h16 : i = 16#5
  · subst i; rfl
  by_cases h14 : i = 14#5
  · subst i; rfl
  by_cases h13 : i = 13#5
  · subst i; rfl
  simp [aligned, ready, pointers, RegMap.set, h17, h16, h14, h13]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)

include hc

theorem align (hs : (r.get 11).toNat % 8 = 0) (hn : (r.get 12).toNat % 8 = 0)
    (hpos : (r.get 10).toNat < (r.get 10 + r.get 12).toNat) :
    path (GF := GF) cpu c 0xffffffff8027856c (gprFile cpu (aligned r))
      alignRows loopPC (gprFile cpu (pointers (ready r) (r.get 10) (r.get 11) (r.get 17))) := by
  let r1 := aligned r
  let r2 := r1.set 15 (r.get 12)
  let r3 := r2.set 16 0
  let r4 := r3.set 13 (r.get 10 + r.get 12)
  have h1 := execSpecF_add (GF := GF) cpu (DFrac.own 1) c 0xffffffff8027856c
    0xffffffff8027856e 11 11 13 (by decide) r1
  rw [show r1.get 13 = 0#64 by rfl, BitVec.add_zero, show r1.get 11 = r1 11 by rfl,
    RegMap.set_self] at h1
  have h2 := execSpecF_sub (GF := GF) cpu (DFrac.own 1) c 0xffffffff8027856e
    0xffffffff80278570 12 12 13 (by decide) r1
  rw [show r1.get 13 = 0#64 by rfl, BitVec.sub_zero, show r1.get 12 = r1 12 by rfl,
    RegMap.set_self] at h2
  have h3 := execSpecF_andi (GF := GF) cpu (DFrac.own 1) c 0xffffffff80278570
    0xffffffff80278574 0xff8#12 15 12 (by decide) r1
  rw [show r1.get 12 = r.get 12 by rfl, show BitVec.signExtend 64 0xff8#12 =
    0xfffffffffffffff8 by decide, highBits hn] at h3
  have h4 := execSpecF_andi (GF := GF) cpu (DFrac.own 1) c 0xffffffff80278574
    0xffffffff80278578 7#12 16 11 (by decide) r2
  rw [show r2.get 11 = r.get 11 by rfl, show BitVec.signExtend 64 7#12 = 7 by decide,
    lowBits hs] at h4
  have h5 := execSpecF_add (GF := GF) cpu (DFrac.own 1) c 0xffffffff80278578
    0xffffffff8027857c 13 14 15 (by decide) r3
  rw [show r3.get 14 = r.get 10 by rfl, show r3.get 15 = r.get 12 by rfl] at h5
  have he := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c 0xffffffff8027857c
    0xffffffff80278580 0x4e#13 16 0 (by decide) .BEQ r4 (by decide +kernel)
  rw [show bcond .BEQ (r4.get 16) (r4.get 0) = true by rfl, ite_eq_left rfl] at he
  have hb := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c 0xffffffff802785ca
    0xffffffff802785ce 0xd6#13 14 13 (by decide) .BGEU r4 (by decide +kernel)
  have hlt : bcond .BGEU (r4.get 14) (r4.get 13) = false := by
    change (!(r.get 10).ult (r.get 10 + r.get 12)) = false
    simp only [BitVec.ult, decide_eq_true hpos, Bool.not_true]
  rw [hlt, ite_eq_right (by decide)] at hb
  have h6 := execSpecF_add (GF := GF) cpu (DFrac.own 1) c 0xffffffff802785ce
    loopPC 16 0 11 (by decide) r4
  rw [show r4.get 0 = 0#64 by rfl, BitVec.zero_add, show r4.get 11 = r.get 11 by rfl,
    show r4.set 16 (r.get 11) = _ from finish r] at h6
  unfold alignRows
  refine step (pc' := 0xffffffff8027856e) hc (h1.frameL _) ?_
  refine step (pc' := 0xffffffff80278570) hc (h2.frameL _) ?_
  refine step (pc' := 0xffffffff80278574) (P' := gprFile cpu r2) hc (h3.frameL _) ?_
  refine step (pc' := 0xffffffff80278578) (P' := gprFile cpu r3) hc (h4.frameL _) ?_
  refine step (pc' := 0xffffffff8027857c) (P' := gprFile cpu r4) hc (h5.frameL _) ?_
  refine step (pc' := 0xffffffff802785ca) hc (he.frameL _) ?_
  refine step (pc' := 0xffffffff802785ce) hc (hb.frameL _) ?_
  exact step hc (h6.frameL _) (done cpu _ _ _)

end M0.Copy
