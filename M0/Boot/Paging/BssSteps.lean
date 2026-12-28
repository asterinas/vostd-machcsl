import M0.Boot.Paging.BssRows
import M0.Boot.Relocate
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

variable [platform : Board] [BootWindow]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
  (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) (r : RegMap)

include hc

/-- Only the boot leaf stays fixed in the supervisor translation rules.
All other addresses and the incoming register file are symbolic. -/
structure Placement (l : KernelLayout) : Prop where
  valid : l.Valid
  leaf : l.kernelBase = 0xffffffff80200000

omit platform [BootWindow] [MachGS hlc GF] [CurCtx] hc in
theorem here : Placement KA.linked := ⟨KA.valid, rfl⟩

namespace Placement
variable {l : KernelLayout}

omit platform [BootWindow] [CurCtx] hc in
theorem range (h : Placement l) : CodeRange l.bssLoop 14 := by
  have hs := h.valid.stack
  have ht := h.valid.text
  have hd := h.valid.data
  have hroot := h.valid.tables
  have he := h.valid.start
  have hb := h.valid.highMap
  simp [h.leaf] at hd hb
  constructor
  · exact h.valid.aligned.2.1
  · rw [he] at hroot
    omega
  · omega

omit platform [BootWindow] [CurCtx] hc in
theorem stop (h : Placement l) : l.bssLoop + 12 = l.bssExit := by
  have hlen := h.valid.text.2.1
  apply BitVec.eq_of_toNat_eq
  simp
  omega

variable (hloc : Placement l)
include hloc

theorem test (va : Addr) :
    path (GF := GF) cpu c l.bssLoop (gprFile cpu (cursor l r va)) (testAt l.bssLoop)
      (if va.toNat < l.bssEnd.toNat then l.bssLoop + 4 else l.bssExit)
      (gprFile cpu (cursor l r va)) := by
  have he : (l.bssLoop + 12).toNat % 2 = 0 := by
    have ha := hloc.range.aligned
    simp
    omega
  have h := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c l.bssLoop (l.bssLoop + 4)
    12#13 5 6 (by decide) .BGEU (cursor l r va) he
  have hp :
      (if bcond .BGEU ((cursor l r va).get 5) ((cursor l r va).get 6) then
        l.bssLoop + BitVec.signExtend 64 12#13 else l.bssLoop + 4) =
      (if va.toNat < l.bssEnd.toNat then l.bssLoop + 4 else l.bssExit) := by
    rw [show (cursor l r va).get 5 = va by rfl, show (cursor l r va).get 6 = l.bssEnd by rfl]
    rw [show BitVec.signExtend 64 12#13 = (12 : Addr) by decide, hloc.stop]
    by_cases hv : va.toNat < l.bssEnd.toNat <;> simp [bcond, BitVec.ult, hv]
  rw [hp] at h
  unfold testAt
  exact step hc (h.frameL _) (done cpu _ _ _) (hloc.range.start (by decide))

theorem store (va : Addr) (old : BitVec 8) (hl : l.bssStart.toNat ≤ va.toNat)
    (hu : va.toNat < l.bssEnd.toNat) :
    path (GF := GF) cpu c (l.bssLoop + 4)
      iprop(gprFile cpu (cursor l r va) ∗ bytesPointsTo (phys va) 1 (DFrac.own 1) old)
      (storeAt l.bssLoop) (l.bssLoop + 8)
      iprop(gprFile cpu (cursor l r va) ∗ bytesPointsTo (phys va) 1 (DFrac.own 1) 0) := by
  have hd := hloc.valid.data
  have ht := hloc.valid.text
  have hm := hloc.range.lower
  simp [hloc.leaf] at hd
  have hram : inRam (phys va) 1 := by
    apply BootWindow.ram
    simp [RamBank.contains, RamBank.limit, kernelWindow, phys]
    omega
  have htr := translate cpu hc va (phys va) (.Store .Data) (Or.inr (Or.inr (Or.inl rfl)))
    ⟨by omega, by omega, rfl⟩
  have heff : (cursor l r va).get 5 + BitVec.signExtend 64 0#12 = va := by
    rw [show (cursor l r va).get 5 = va by rfl, show BitVec.signExtend 64 0#12 = 0#64 by decide,
      BitVec.add_zero]
  have hs := execSpecF_sbMapped cpu c false KA.rootPPN hc.hok (T cpu) (token cpu)
    (l.bssLoop + 4) (l.bssLoop + 8) 0#12 5 0 (cursor l r va) (phys va) old hram
    (by rw [heff]; exact htr)
  unfold storeAt
  refine stepAt hc hs (done cpu _ _ _) (hloc.range.atOffset 4 rfl (by decide)) ?_
  change l.bssLoop + 4 + 4 = l.bssLoop + 8
  rw [BitVec.add_assoc]
  rfl

theorem advance (va : Addr) :
    path (GF := GF) cpu c (l.bssLoop + 8) (gprFile cpu (cursor l r va))
      (nextAt l.bssLoop) l.bssLoop (gprFile cpu (cursor l r (va + 1))) := by
  have h1 := execSpecF_addi (GF := GF) cpu (DFrac.own 1) c (l.bssLoop + 8)
    (l.bssLoop + 10) 1#12 5 5 (by decide) (cursor l r va)
  have hr : (cursor l r va).set 5 ((cursor l r va).get 5 + BitVec.signExtend 64 1#12) =
      cursor l r (va + 1) := by
    rw [show (cursor l r va).get 5 = va by rfl]
    unfold cursor
    rw [overwrite]
    rfl
  rw [hr] at h1
  have hj : l.bssLoop + 10 + BitVec.signExtend 64 0x1ffff6#21 = l.bssLoop := by
    rw [BitVec.add_assoc, show (10 : Addr) + BitVec.signExtend 64 0x1ffff6#21 = 0#64 by decide,
      BitVec.add_zero]
  have h2 := execSpecF_j (GF := GF) cpu (DFrac.own 1) c (l.bssLoop + 10)
    (l.bssLoop + 12) 0x1ffff6#21 (cursor l r (va + 1)) (by rw [hj]; exact hloc.range.aligned)
  rw [hj] at h2
  unfold nextAt
  refine stepAt hc (h1.frameL _) ?_ (hloc.range.atOffset 8 rfl (by decide)) ?_
  · refine stepAt hc (h2.frameL _) (done cpu _ _ _) (hloc.range.atOffset 10 rfl (by decide)) ?_
    change l.bssLoop + 10 + 2 = l.bssLoop + 12
    rw [BitVec.add_assoc]
    rfl
  · change l.bssLoop + 8 + 2 = l.bssLoop + 10
    rw [BitVec.add_assoc]
    rfl

end Placement
end M0.Bss
