import M0.Memory.Copy.Align

/-! The tail is empty for a multiple of eight. The stack pointer is
restored and the call returns via ra. Only t1 and a1 through a7 change. -/

namespace M0.Copy
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def lastRegs (l : KernelLayout) (r : RegMap) (v : Addr) :=
  pointers (ready l r) (r.get 10 + r.get 12) (r.get 11 + r.get 12) v

theorem preservedAt (l : KernelLayout) {i : Reg} (r : RegMap) (v : Addr)
    (ht : i ≠ 6) (ha : i.toNat ≤ 10 ∨ 18 ≤ i.toNat) :
    (returnedAt l r v).get i = r.get i := by
  have h (j : Reg) (hl : 11 ≤ j.toNat) (hu : j.toNat ≤ 17) : i ≠ j := by
    intro he
    subst j
    omega
  unfold returnedAt
  simp only [RegMap.get, RegMap.set, ite_eq_right ht,
    ite_eq_right (h 11 (by decide) (by decide)),
    ite_eq_right (h 12 (by decide) (by decide)),
    ite_eq_right (h 13 (by decide) (by decide)),
    ite_eq_right (h 14 (by decide) (by decide)),
    ite_eq_right (h 15 (by decide) (by decide)),
    ite_eq_right (h 16 (by decide) (by decide)),
    ite_eq_right (h 17 (by decide) (by decide))]

private theorem finish (l : KernelLayout) (r : RegMap) (v : Addr) :
    ((((lastRegs l r v).set 11 (r.get 11 + r.get 12)).set 12 0).set 14
      (r.get 10 + r.get 12)).set 2 (r.get 2) = returnedAt l r v := by
  funext i
  by_cases h2 : i = 2#5
  · subst i; rfl
  by_cases h14 : i = 14#5
  · subst i; rfl
  by_cases h11 : i = 11#5
  · subst i; rfl
  by_cases h12 : i = 12#5
  · subst i; rfl
  by_cases h13 : i = 13#5
  · subst i; rfl
  by_cases h15 : i = 15#5
  · subst i; rfl
  by_cases h16 : i = 16#5
  · subst i; rfl
  by_cases h17 : i = 17#5
  · subst i; rfl
  simp [RegMap.set, returnedAt, lastRegs, pointers, ready, adjusted, h2, h14,
    h11, h12, h13, h15, h16, h17]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)

variable {l : KernelLayout} (loc : Placement l)
include hc loc

theorem leave (v : Addr) (hn : (r.get 12).toNat % 8 = 0) :
    path (GF := GF) cpu c (l.memcpyImpl + 0xa0) (gprFile cpu (lastRegs l r v))
      (exitAt l) (jumpPc (r.get 1)) (gprFile cpu (returnedAt l r v)) := by
  let r1 := lastRegs l r v
  let r2 := r1.set 11 (r.get 11 + r.get 12)
  let r3 := r2.set 12 0
  let r4 := r3.set 14 (r.get 10 + r.get 12)
  have hj := execSpecF_j (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0xa0) (l.memcpyImpl + 0xa2)
    0xc0#21 r1 (by have := loc.body.aligned; simp; omega)
  rw [BitVec.add_assoc] at hj
  have h1 := execSpecF_add (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0x160)
    (l.memcpyImpl + 0x162) 11 11 15 (by decide) r1
  rw [show r1.get 11 = r.get 11 by rfl, show r1.get 15 = r.get 12 by rfl] at h1
  have h2 := execSpecF_andi (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0x162)
    (l.memcpyImpl + 0x164) 7#12 12 12 (by decide) r2
  rw [show r2.get 12 = r.get 12 by rfl, show BitVec.signExtend 64 7#12 = 7 by decide,
    lowBits hn] at h2
  have h3 := execSpecF_add (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0x164)
    (l.memcpyImpl + 0x168) 14 13 12 (by decide) r3
  rw [show r3.get 13 = r.get 10 + r.get 12 by rfl, show r3.get 12 = 0#64 by rfl,
    BitVec.add_zero] at h3
  have hb := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0x168)
    (l.memcpyImpl + 0x16c) 0x14#13 13 14 (by decide) .BGEU r4 (by have := loc.body.aligned; simp; omega)
  have hge : bcond .BGEU (r4.get 13) (r4.get 14) = true := by
    rw [show r4.get 13 = r4.get 14 by rfl]
    simp [bcond, BitVec.ult]
  rw [hge, ite_eq_left rfl, BitVec.add_assoc] at hb
  have h4 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (l.memcpyImpl + 0x17c)
    (l.memcpyImpl + 0x17e) 16#12 2 2 (by decide) r4
  rw [show r4.get 2 = r.get 2 - 16 by rfl, show BitVec.signExtend 64 16#12 = 16 by decide,
    BitVec.sub_add_cancel, show r4.set 2 (r.get 2) = returnedAt l r v from finish l r v] at h4
  have ht := execSpecF_tail (GF := GF) cpu (DFrac.own 1) c false hc.hok.1 (l.memcpyImpl + 0x17e)
    (l.memcpyImpl + 0x180) 0#12 1 (returnedAt l r v)
  rw [show (returnedAt l r v).get 1 = r.get 1 by rfl, show BitVec.signExtend 64 0#12 = 0#64 by
    decide, BitVec.add_zero] at ht
  unfold exitAt
  refine stepAt (pc' := (l.memcpyImpl + 0x160)) hc (hj.frameL _) ?_
    (loc.body.atOffset 0xa0 rfl (by decide))
    (by change l.memcpyImpl + 0xa0 + 2 = l.memcpyImpl + 0xa2; rw [BitVec.add_assoc]; rfl)
  refine stepAt (pc' := (l.memcpyImpl + 0x162)) (P' := gprFile cpu r2) hc (h1.frameL _) ?_
    (loc.body.atOffset 0x160 rfl (by decide))
    (by change l.memcpyImpl + 0x160 + 2 = l.memcpyImpl + 0x162; rw [BitVec.add_assoc]; rfl)
  refine stepAt (pc' := (l.memcpyImpl + 0x164)) (P' := gprFile cpu r3) hc (h2.frameL _) ?_
    (loc.body.atOffset 0x162 rfl (by decide))
    (by change l.memcpyImpl + 0x162 + 2 = l.memcpyImpl + 0x164; rw [BitVec.add_assoc]; rfl)
  refine stepAt (pc' := (l.memcpyImpl + 0x168)) (P' := gprFile cpu r4) hc (h3.frameL _) ?_
    (loc.body.atOffset 0x164 rfl (by decide))
    (by change l.memcpyImpl + 0x164 + 4 = l.memcpyImpl + 0x168; rw [BitVec.add_assoc]; rfl)
  refine stepAt (pc' := (l.memcpyImpl + 0x17c)) hc (hb.frameL _) ?_
    (loc.body.atOffset 0x168 rfl (by decide))
    (by change l.memcpyImpl + 0x168 + 4 = l.memcpyImpl + 0x16c; rw [BitVec.add_assoc]; rfl)
  refine stepAt (pc' := (l.memcpyImpl + 0x17e)) hc (h4.frameL _) ?_
    (loc.body.atOffset 0x17c rfl (by decide))
    (by change l.memcpyImpl + 0x17c + 2 = l.memcpyImpl + 0x17e; rw [BitVec.add_assoc]; rfl)
  exact stepAt hc (ht.frameL _) (done cpu _ _ _)
    (loc.body.atOffset 0x17e rfl (by decide))
    (by change l.memcpyImpl + 0x17e + 2 = l.memcpyImpl + 0x180; rw [BitVec.add_assoc]; rfl)

end M0.Copy
