import M0.DeviceTree.Parser.RustFdtBits
import M0.DeviceTree.Parser.RustFdtRows

/-! Header validation, through the last failure branch before the
constructor saves its callee-saved registers. The size and magic tests
are discharged for a symbolic firmware header. -/

namespace M0.Rust.Fdt

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode
open M0.Bare M0.Mapped

set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

def sizeRegs (r : RegMap) (h : Header) : RegMap := run h r sizeMoves

def parseRegs (r : RegMap) (h : Header) : RegMap :=
  run h ((sizeRegs r h).set 13 40) magicMoves

theorem size_output (r : RegMap) (h : Header) :
    (sizeRegs r h).get 12 = sizeValue h := by rfl

theorem magic_output (r : RegMap) (h : Header) (ha : Accepts h) :
    (parseRegs r h).get 13 = (parseRegs r h).get 14 := by
  obtain ⟨h0, h1, h2, h3⟩ := magic_bytes h ha
  change ((BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (u (h 1)) <<< 8) ||| u (h 0)) |||
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (u (h 2)) <<< 16) |||
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (u (h 3)) <<< 24))) =
      BitVec.signExtend 64 (0xedfe1#20 ++ 0#12) + BitVec.signExtend 64 0xdd0#12
  rw [h0, h1, h2, h3]
  decide +kernel

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

private theorem bound {cpu : CPU} {c : MConf} {pc pb pn pf : Addr}
    {r : RegMap} {F Q : IProp GF} {i b : Row} {tail : Switch.Code}
    (hc : Config (GF := GF) c) (hsize : 40 ≤ (r.get 12).toNat)
    (k : BitVec 12) (off : BitVec 13)
    (htail : path cpu c pn iprop(gprFile cpu (r.set 13 (BitVec.signExtend 64 k)) ∗ F) tail pf Q)
    (hi : i.op.ast = .ITYPE (k, .Regidx 0, .Regidx 13, .ADDI) := by rfl)
    (hb : b.op.ast = .BTYPE (off, .Regidx 13, .Regidx 12, .BLTU) := by rfl)
    (hpc : i.npc pc = pb := by decide +kernel)
    (hpn : b.npc pb = pn := by decide +kernel)
    (hk : (BitVec.signExtend 64 k).toNat ≤ 40 := by decide +kernel)
    (htgt : (pb + BitVec.signExtend 64 off).toNat % 2 = 0 := by decide +kernel)
    (hf : fetchOK pc := by exact ⟨BootWindow.ram (by decide +kernel), by decide +kernel⟩) (hfb : fetchOK pb := by exact ⟨BootWindow.ram (by decide +kernel), by decide +kernel⟩) :
    path cpu c pc iprop(gprFile cpu r ∗ F) ((pc, i) :: (pb, b) :: tail) pf Q := by
  let r' := r.set 13 (BitVec.signExtend 64 k)
  have hge : bcond .BLTU (r'.get 12) (r'.get 13) = false := by
    change (r.get 12).ult (BitVec.signExtend 64 k) = false
    simp only [BitVec.ult, decide_eq_false_iff_not]
    omega
  have hbranch := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c pb pn off 12 13 (by decide)
    .BLTU r' htgt
  rw [hge, ite_eq_right (by decide)] at hbranch
  refine step (pc' := pb) (P' := iprop(gprFile cpu r' ∗ F)) hc ?_
    (step hc ?_ htail hfb) hf
  · rw [hi, hpc]
    exact regWrite (execSpecF_addi cpu _ c _ _ k 13 0#5 (by decide) r) _
      (by rw [RegMap.get_zero, BitVec.zero_add])
  · rw [hb, hpn]
    exact (hbranch.frame _).frameL _

theorem boundPath (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hsize : 40 ≤ (r.get 12).toNat) (F : IProp GF) :
    path cpu c (rv_pc% KA.fromPtr [12]) iprop(gprFile cpu r ∗ F)
      boundRows (rv_pc% KA.fromPtr [28]) iprop(gprFile cpu (r.set 13 40) ∗ F) := by
  unfold boundRows
  refine bound (pn := (rv_pc% KA.fromPtr [14])) hc hsize 4 0x1ce ?_
  refine bound (pn := (rv_pc% KA.fromPtr [16])) hc hsize 12 0x1c8 ?_
  refine bound (pn := (rv_pc% KA.fromPtr [18])) hc hsize 16 0x1c2 ?_
  refine bound (pn := (rv_pc% KA.fromPtr [20])) hc hsize 20 0x1bc ?_
  refine bound (pn := (rv_pc% KA.fromPtr [22])) hc hsize 24 0x1b6 ?_
  refine bound (pn := (rv_pc% KA.fromPtr [24])) hc hsize 28 0x1b0 ?_
  refine bound (pn := (rv_pc% KA.fromPtr [26])) hc hsize 32 0x1a8 ?_
  refine bound (pn := (rv_pc% KA.fromPtr [28])) hc hsize 40 0x1a0 ?_
  simp only [RegMap.set_set_same]
  exact done cpu _ _ _

theorem parsePath {blob : Addr} (place : Reachable blob) (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (r : RegMap) (hptr : r.get 11 = linearVA blob) (h : Header) (ha : Accepts h) (F : IProp GF) :
    path cpu c fdtEntry iprop(gprFile cpu r ∗ headerAt blob h ∗ F)
      parseRows (rv_pc% KA.fromPtr [41]) iprop(gprFile cpu (parseRegs r h) ∗ headerAt blob h ∗ F) := by
  have hl := linear cpu c hc place
  let r1 := sizeRegs r h
  let r2 := r1.set 13 40
  let r3 := parseRegs r h
  have hsize : 40 ≤ (r1.get 12).toNat := size_ge h ha
  have hb := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c fdtEntry (rv_pc% KA.fromPtr [1])
    0x202 11 0#5 (by decide) .BEQ r (by decide +kernel)
  rw [hptr, RegMap.get_zero, beq_ne _ (linearVA_ne_zero place.mapped), ite_eq_right (by decide)] at hb
  have hmagic := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c (rv_pc% KA.fromPtr [40]) (rv_pc% KA.fromPtr [41])
    0x18a 13 14 (by decide) .BNE r3 (by decide +kernel)
  rw [show r3.get 13 = r3.get 14 from magic_output r h ha, bcond, bne_self_eq_false,
    ite_eq_right (by decide)] at hmagic
  have hn : path cpu c fdtEntry iprop(gprFile cpu r ∗ headerAt blob h ∗ F)
      nonnullRows (rv_pc% KA.fromPtr [1]) iprop(gprFile cpu r ∗ headerAt blob h ∗ F) := by
    unfold nonnullRows
    exact step hc ((hb.frame _).frameL _) (done cpu _ _ _)
  have hm : path cpu c (rv_pc% KA.fromPtr [40]) iprop(gprFile cpu r3 ∗ headerAt blob h ∗ F)
      magicRows (rv_pc% KA.fromPtr [41]) iprop(gprFile cpu r3 ∗ headerAt blob h ∗ F) := by
    unfold magicRows
    exact step hc ((hmagic.frame _).frameL _) (done cpu _ _ _)
  have hs := read_path cpu c hc hl (rv_pc% KA.fromPtr [1]) (rv_pc% KA.fromPtr [12]) r hptr h F sizeMoves
  have hx := boundPath cpu c hc r1 hsize iprop(headerAt blob h ∗ F)
  have hy := read_path cpu c hc hl (rv_pc% KA.fromPtr [28]) (rv_pc% KA.fromPtr [40]) r2 hptr h F magicMoves
  exact (((hn.append hs).append hx).append hy).append hm

end M0.Rust.Fdt
