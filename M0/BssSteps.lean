import M0.BssRows
import MachCSL.WpMappedMem

/-! Supervisor execution for both outcomes of the loop guard, the
single-byte store, and the back edge. -/

namespace M0.Bss
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare M0.Mapped

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem overwrite (r : RegMap) (i : Reg) (x y : Addr) :
    (r.set i x).set i y = r.set i y := by
  funext k
  by_cases h : k = i <;> simp [RegMap.set, h]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)

include hc

theorem setup :
    path (GF := GF) cpu c (highPC + 4) (gprFile cpu (M0.finalRegs r)) setupRows
      loopPC (gprFile cpu (atPtr r startVA)) := by
  let r0 := M0.finalRegs r
  let r1 := r0.set 5 startVA
  let r2 := r1.set 6 0xffffffff8028f1aa
  have h1 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (highPC + 4) 0xffffffff8025e1aa
    0x82e#12 5 5 (by decide) r0
  rw [show r0.get 5 + BitVec.signExtend 64 0x82e#12 = startVA by
    simp +decide [r0, M0.finalRegs, RegMap.get, highPC, startVA]] at h1
  have h2 := execSpecF_auipc (GF := GF) cpu (DFrac.own 1) c 0xffffffff8025e1aa
    0xffffffff8025e1ae 0x31 6 (by decide) r1
  have h3 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c 0xffffffff8025e1ae loopPC
    0x41e#12 6 6 (by decide) r2
  rw [show r2.get 6 + BitVec.signExtend 64 0x41e#12 = endVA by
    simp +decide [r2, RegMap.get, endVA], show r2.set 6 endVA = atPtr r startVA by
      unfold r2 r1 r0 atPtr
      rw [overwrite, RegMap.set_comm _ 5 6 _ _ (by decide)]] at h3
  unfold setupRows
  refine step (pc' := 0xffffffff8025e1aa) (P' := gprFile cpu r1) hc (h1.frameL _) ?_
  refine step (pc' := 0xffffffff8025e1ae) (P' := gprFile cpu r2) hc (h2.frameL _) ?_
  refine step (pc' := loopPC) (P' := gprFile cpu (atPtr r startVA)) hc (h3.frameL _) ?_
  exact done cpu _ _ _

theorem test (va : Addr) :
    path (GF := GF) cpu c loopPC (gprFile cpu (atPtr r va)) testRows
      (if va.toNat < endVA.toNat then 0xffffffff8025e1b6 else exitPC) (gprFile cpu (atPtr r va)) := by
  have h := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c loopPC 0xffffffff8025e1b6
    12#13 5 6 (by decide) .BGEU (atPtr r va) (by decide +kernel)
  have hp :
      (if bcond .BGEU ((atPtr r va).get 5) ((atPtr r va).get 6) then
        loopPC + BitVec.signExtend 64 12#13 else 0xffffffff8025e1b6) =
      (if va.toNat < endVA.toNat then 0xffffffff8025e1b6 else exitPC) := by
    rw [show (atPtr r va).get 5 = va by rfl, show (atPtr r va).get 6 = endVA by rfl]
    by_cases hv : va.toNat < endVA.toNat <;> simp [bcond, BitVec.ult, hv]
    rfl
  rw [hp] at h
  unfold testRows
  refine step (pc' := if va.toNat < endVA.toNat then 0xffffffff8025e1b6 else exitPC)
    (P' := gprFile cpu (atPtr r va)) hc (h.frameL _) ?_
  exact done cpu _ _ _

theorem store (va : Addr) (old : BitVec 8) (hl : startVA.toNat ≤ va.toNat)
    (hu : va.toNat < endVA.toNat) :
    path (GF := GF) cpu c 0xffffffff8025e1b6
      iprop(gprFile cpu (atPtr r va) ∗ bytesPointsTo (phys va) 1 (DFrac.own 1) old)
      storeRows 0xffffffff8025e1ba
      iprop(gprFile cpu (atPtr r va) ∗ bytesPointsTo (phys va) 1 (DFrac.own 1) 0) := by
  simp [startVA, endVA] at hl hu
  have hram : inRam (phys va) 1 := by
    simp [inRam, ramBase, ramEnd, phys]
    omega
  have htr := translate cpu hc va (phys va) (.Store .Data) (Or.inr (Or.inr (Or.inl rfl)))
    ⟨by omega, by omega, rfl⟩
  have heff : (atPtr r va).get 5 + BitVec.signExtend 64 0#12 = va := by
    rw [show (atPtr r va).get 5 = va by rfl, show BitVec.signExtend 64 0#12 = 0#64 by decide,
      BitVec.add_zero]
  have hs := execSpecF_sbMapped cpu c false 0x80201 hc.hok (T cpu) (token cpu)
    0xffffffff8025e1b6 0xffffffff8025e1ba 0#12 5 0 (atPtr r va) (phys va) old hram
    (by rw [heff]; exact htr)
  unfold storeRows
  refine step (pc' := 0xffffffff8025e1ba)
    (P' := iprop(gprFile cpu (atPtr r va) ∗ bytesPointsTo (phys va) 1 (DFrac.own 1) 0)) hc hs ?_
  exact done cpu _ _ _

theorem advance (va : Addr) :
    path (GF := GF) cpu c 0xffffffff8025e1ba (gprFile cpu (atPtr r va)) nextRows loopPC
      (gprFile cpu (atPtr r (va + 1))) := by
  have h1 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c 0xffffffff8025e1ba
    0xffffffff8025e1bc 1#12 5 5 (by decide) (atPtr r va)
  have hr : (atPtr r va).set 5 ((atPtr r va).get 5 + BitVec.signExtend 64 1#12) =
      atPtr r (va + 1) := by
    rw [show (atPtr r va).get 5 = va by rfl]
    unfold atPtr
    rw [overwrite]
    rfl
  rw [hr] at h1
  have h2 := execSpecF_j (GF := GF) cpu (DFrac.own 1) c 0xffffffff8025e1bc
    0xffffffff8025e1be 0x1ffff6 (atPtr r (va + 1)) (by decide +kernel)
  unfold nextRows
  refine step (pc' := 0xffffffff8025e1bc) (P' := gprFile cpu (atPtr r (va + 1))) hc (h1.frameL _) ?_
  refine step (pc' := loopPC) (P' := gprFile cpu (atPtr r (va + 1))) hc (h2.frameL _) ?_
  exact done cpu _ _ _

end M0.Bss
