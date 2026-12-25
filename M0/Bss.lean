import M0.BssLoop

/-! From the first high AUIPC's continuation through the jump to Rust.
The returned register map also records gp and the completed BSS cursor. -/

namespace M0.Bss
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)

include hc

theorem exitPath :
    path (GF := GF) cpu c exitPC (gprFile cpu (atPtr r endVA))
      exitRows rustPC (gprFile cpu (rustRegs r)) := by
  let r0 := atPtr r endVA
  let r1 := r0.set 3 0xffffffff8028b1be
  let r2 := r0.set 3 0xffffffff8028b408
  let r3 := r2.set 5 0xffffffff802601c6
  let r4 := rustRegs r
  have h2 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c 0xffffffff8025e1c2
    0xffffffff8025e1c6 0x24a#12 3 3 (by decide) r1
  have he2 : r1.set 3 (r1.get 3 + BitVec.signExtend 64 0x24a#12) = r2 := by
    rw [show r1.get 3 = 0xffffffff8028b1be by rfl]
    funext i
    by_cases h : i = 3#5 <;> simp +decide [RegMap.set, r2, r1, h]
  rw [he2] at h2
  have h4 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c 0xffffffff8025e1ca
    0xffffffff8025e1ce 0x418#12 5 5 (by decide) r3
  have he4 : r3.set 5 (r3.get 5 + BitVec.signExtend 64 0x418#12) = r4 := by
    rw [show r3.get 5 = 0xffffffff802601c6 by rfl]
    funext i
    by_cases h : i = 5#5 <;> simp +decide [RegMap.set, r4, rustRegs, rustPC, r3, r2, r0, h]
  rw [he4] at h4
  have hj := execSpecF_ret (GF := GF) cpu (DFrac.own 1) c false hc.hok.1
    0xffffffff8025e1ce 0xffffffff8025e1d0 5 r4
  rw [show r4.get 5 = rustPC by rfl, show jumpPc rustPC = rustPC by decide +kernel] at hj
  unfold exitRows
  refine step (pc' := 0xffffffff8025e1c2) (P' := gprFile cpu r1) hc
    ((execSpecF_auipc cpu _ _ _ _ 0x2d 3 (by decide) r0).frameL _) ?_
  refine step (pc' := 0xffffffff8025e1c6) (P' := gprFile cpu r2) hc (h2.frameL _) ?_
  refine step (pc' := 0xffffffff8025e1ca) (P' := gprFile cpu r3) hc
    ((execSpecF_auipc cpu _ _ _ _ 2 5 (by decide) r2).frameL _) ?_
  refine step (pc' := 0xffffffff8025e1ce) (P' := gprFile cpu r4) hc (h4.frameL _) ?_
  refine step (pc' := rustPC) (P' := gprFile cpu r4) hc (hj.frameL _) ?_
  exact done cpu _ _ _

theorem toRust (bytes : Nat → BitVec 8) :
    path (GF := GF) cpu c (highPC + 4)
      iprop(gprFile cpu (M0.finalRegs r) ∗ region startPA bytes size)
      rows rustPC
      iprop(gprFile cpu (rustRegs r) ∗ region startPA (fun _ => 0) size) :=
  (((setup cpu hc r).frame _).append (allBytes cpu hc r bytes)).append ((exitPath cpu hc r).frame _)

end M0.Bss
