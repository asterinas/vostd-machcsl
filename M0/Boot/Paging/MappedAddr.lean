import M0.Boot.Paging.Switch

/-! The entire high bootstrap leaf. No assumptions on the low 21 bits are
needed for the SV48 translation, including at a 4 KiB page boundary. -/

namespace M0.Mapped
open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxHeartbeats 1200000

def phys (pc : Addr) : Addr := pc - 0xffffffff00000000

def physLinear (va : Addr) : Addr := va - 0xffff800000000000

private theorem canonicalHigh (va : Addr) (hl : 0xffff800000000000 ≤ va.toNat) :
    PagingMode.sv48.canonical va := by
  unfold PagingMode.canonical
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, BitVec.msb_eq_decide, BitVec.toNat_setWidth]
  simp only [show PagingMode.sv48.width = 48 by rfl, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero, Nat.reducePow, Nat.reduceSub]
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

theorem geometry (va : Addr) (hl : 0xffffffff80200000 ≤ va.toNat)
    (hu : va.toNat < 0xffffffff80400000) :
    PagingMode.sv48.canonical va ∧
    sameLeafIndices 1 3 (PagingMode.sv48.vpnOf highPC) (PagingMode.sv48.vpnOf va) ∧
    paOf (pagePpn 1 KA.basePPN (PagingMode.sv48.vpnOf va)) va = phys va := by
  refine ⟨canonicalHigh va (by omega), ?_, ?_⟩
  · intro i hi hj
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals
      apply BitVec.eq_of_toNat_eq
      simp [vpnIdx, PagingMode.vpnOf, show PagingMode.sv48.vpnBits = 36 by rfl,
        highPC, KA.bsp_boot_virt, Nat.shiftRight_eq_div_pow]
      omega
  · apply BitVec.eq_of_toNat_eq
    rw [show KA.basePPN = 0x80200 by decide +kernel]
    unfold paOf pagePpn PagingMode.vpnOf phys
    rw [BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add, BitVec.toNat_setWidth,
      BitVec.toNat_append_eq_mul_add]
    simp [show PagingMode.sv48.vpnBits = 36 by rfl, Nat.shiftRight_eq_div_pow]
    omega

theorem linearGeometry (va : Addr) (hl : 0xffff800000000000 ≤ va.toNat)
    (hu : va.toNat < 0xffff808000000000) :
    PagingMode.sv48.canonical va ∧
    sameLeafIndices 3 3 linearMapping.vpn (PagingMode.sv48.vpnOf va) ∧
    paOf (pagePpn 3 0 (PagingMode.sv48.vpnOf va)) va = physLinear va := by
  refine ⟨canonicalHigh va (by omega), ?_, ?_⟩
  · intro i hi hj
    obtain rfl : i = 3 := by omega
    apply BitVec.eq_of_toNat_eq
    simp [linearMapping, vpnIdx, PagingMode.vpnOf,
      show PagingMode.sv48.vpnBits = 36 by rfl, Nat.shiftRight_eq_div_pow]
    omega
  · apply BitVec.eq_of_toNat_eq
    unfold paOf pagePpn PagingMode.vpnOf physLinear
    rw [BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add, BitVec.toNat_setWidth,
      BitVec.toNat_append_eq_mul_add]
    simp [show PagingMode.sv48.vpnBits = 36 by rfl, Nat.shiftRight_eq_div_pow]
    omega

variable [platform : Board]
variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

structure Config (c : MConf) : Prop where
  hok : PagingMode.sv48.SConfKpt (GF := GF) c KA.rootPPN false
  hmie : c.mie &&& ~~~c.mideleg = 0#64
  he : c.menvcfg = menvcfgS

variable [CurCtx]

abbrev T (cpu : CPU) : IProp GF :=
  PagingMode.sv48.bootDual cpu (highMapping (.own 1)) linearMapping outsideBoot

theorem token [TorRam] (cpu : CPU) : T (GF := GF) cpu ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ T cpu) :=
  PagingMode.sv48.bootDual_token cpu _ _

theorem fromHigh [TorRam] (cpu : CPU) :
    highPage cpu (DFrac.own 1) ∗ bytesPointsTo (KA.rootPageTable + 0x800) 8 (DFrac.own 1) (bootLeaf 0)
      ⊢ T (GF := GF) cpu := by
  iintro ⟨Hh, Hl⟩
  iapply (PagingMode.sv48.bootDual_intro (other := outsideBoot) cpu (highMapping (.own 1)) linearMapping)
  unfold highPage
  iframe Hh
  unfold BootMapping.words
  have he : linearMapping.path.ptrsTo (GF := GF) linearMapping.vpn 3 3 = iprop(emp) := by rfl
  rw [show linearMapping.leaf = 3 by rfl, show PagingMode.sv48.rootLevel = 3 by rfl, he]
  isplitr [Hl]
  · iempintro
  rw [show linearMapping.path.addr linearMapping.vpn 3 = (KA.rootPageTable + 0x800) by decide +kernel,
    show linearMapping.path.frac 3 = DFrac.own 1 by rfl, show linearMapping.ppn = 0 by rfl]
  iexact Hl

/-- Keep both bootstrap translations live while tracking the exact
software bits in the high mapping's non-leaf words. -/
def highWithRSW (rsw : Nat → BitVec 2) : BootMapping .sv48 :=
  { highMapping (.own 1) with path := { highPath (.own 1) with rsw := rsw } }

abbrev withRSW (cpu : CPU) (rsw : Nat → BitVec 2)
    (other : BitVec PagingMode.sv48.vpnBits → TLB_Entry → Prop := outsideBoot) : IProp GF :=
  PagingMode.sv48.bootDual cpu (highWithRSW rsw) linearMapping other

theorem translateWith [BootWindow] {other : BitVec PagingMode.sv48.vpnBits → TLB_Entry → Prop}
    (rsw : Nat → BitVec 2) (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (va pa : Addr) (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (hrange : 0xffffffff80200000 ≤ va.toNat ∧ va.toNat < 0xffffffff80400000 ∧ phys va = pa :=
      by decide +kernel) :
    transSpecA cpu c (withRSW (GF := GF) cpu rsw other) va acc pa := by
  obtain ⟨hl, hu, rfl⟩ := hrange
  obtain ⟨hcanon, hi, hpa⟩ := geometry va hl hu
  rw [← hpa]
  exact PagingMode.sv48.swp_translateAddr_bootDual_left cpu (.own 1) c false
    (highWithRSW rsw) linearMapping hc.hok va hcanon acc hacc
    (by change (1 : Nat) ≤ 3; decide)
    (by change pageAligned 1 KA.basePPN; decide) (high_addresses (.own 1)) hi
    (disjointMappings (.own 1))

theorem translateLinearWith [BootWindow] {other : BitVec PagingMode.sv48.vpnBits → TLB_Entry → Prop}
    (rsw : Nat → BitVec 2) (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (va pa : Addr) (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (hrange : 0xffff800000000000 ≤ va.toNat ∧ va.toNat < 0xffff808000000000 ∧ physLinear va = pa :=
      by decide +kernel) :
    transSpecA cpu c (withRSW (GF := GF) cpu rsw other) va acc pa := by
  obtain ⟨hl, hu, rfl⟩ := hrange
  obtain ⟨hcanon, hi, hpa⟩ := linearGeometry va hl hu
  have ha : linearMapping.path.validTo linearMapping.vpn 3 3 := by
    intro i h1 h3
    obtain rfl : i = 3 := by omega
    exact ⟨BootWindow.ram (by decide +kernel), by decide +kernel⟩
  rw [← hpa]
  exact PagingMode.sv48.swp_translateAddr_bootDual_right cpu (.own 1) c false
    (highWithRSW rsw) linearMapping hc.hok va hcanon acc hacc (by decide)
    (by decide) ha hi (disjointMappings (.own 1))

theorem translate [BootWindow] (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (va pa : Addr) (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (hrange : 0xffffffff80200000 ≤ va.toNat ∧ va.toNat < 0xffffffff80400000 ∧ phys va = pa :=
      by decide +kernel) :
    transSpecA cpu c (T (GF := GF) cpu) va acc pa :=
  translateWith (fun _ => 0) cpu hc va pa acc hacc hrange

theorem translateLinear [BootWindow] (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c)
    (va pa : Addr) (acc : MemoryAccessType mem_payload) (hacc : kernelAccess acc)
    (hrange : 0xffff800000000000 ≤ va.toNat ∧ va.toNat < 0xffff808000000000 ∧ physLinear va = pa :=
      by decide +kernel) :
    transSpecA cpu c (T (GF := GF) cpu) va acc pa :=
  translateLinearWith (fun _ => 0) cpu hc va pa acc hacc hrange

end M0.Mapped
