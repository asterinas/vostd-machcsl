import M0.Boot.Firmware.ResetRows

/-! Execute the firmware in ordinary machine-mode cycles, using direct
physical fetches and the PMP configuration active at each instruction. -/

namespace M0.Reset
open MachCSL LeanRV64D LeanRV64D.Functions Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxRecDepth 32768
set_option maxHeartbeats 460000

/-- Only this small machine-mode stub executes at the linked reset vector. -/
class StubWindow [platform : Board] : Prop extends BootWindow where
  base : machine.ram.base = pc.toNat

instance : @StubWindow referenceBoard where
  base := rfl

variable [platform : Board]

theorem StubWindow.reset [StubWindow] : resetVector = pc := by
  rw [resetVector, StubWindow.base]
  rfl

theorem StubWindow.ram [StubWindow] {a : PAddr} {n : Nat}
    (h : (RamBank.mk pc.toNat 0x200000).contains a n) : inRam a n :=
  RamBank.Within.contains (large := machine.ram)
    ⟨Nat.le_of_eq StubWindow.base, Nat.le_trans (by decide) BootWindow.covered.2⟩ h

variable {cpu : CPU} {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

private abbrev dq := DFrac.own 1

private def Stage (c : MConf) (a : Addr) (rs : List Row) (P : IProp GF)
    (d : MConf) (b : Addr) (Q : IProp GF) : Prop :=
  code a rs ∗ mConf cpu dq c ∗ clockCells cpu ∗ pcIs cpu a ∗ P ∗
    (mConf cpu dq d -∗ clockCells cpu -∗ pcIs cpu b -∗ Q -∗ wpLoop cpu)
    ⊢ wpLoop cpu

private theorem done (c : MConf) (a : Addr) (P : IProp GF) :
    Stage (cpu := cpu) c a [] P c a P := by
  unfold Stage
  iintro ⟨_, Hc, Hclk, Hpc, HP, HΦ⟩
  iapply HΦ $$ Hc Hclk Hpc HP

private theorem step {c c' d : MConf} {a b : Addr} {i : Row} {rs : List Row}
    {P P' Q : IProp GF} (hc : MConf.ok (GF := GF) c)
    (hex : execSpec cpu dq c c' i.op.ast a (a + 4) (a + 4) P P')
    (ht : Stage (cpu := cpu) c' (a + 4) rs P' d b Q)
    (hram : inRam a 4 := by exact StubWindow.ram (by decide +kernel)) (he : a.toNat % 2 = 0 := by decide +kernel)
    (hw : i.rvc = false := by rfl) :
    Stage (cpu := cpu) c a (i :: rs) P d b Q := by
  have hi := i.instr (GF := GF) a hram he
  rw [hw] at hi
  unfold Stage code at ht ⊢
  rw [List.map_cons, words]
  iintro ⟨⟨Hi, Htail⟩, Hc, Hclk, Hp, HP, HΦ⟩
  ihave Hi := hi $$ Hi
  iapply (wpLoop_m_instrPhys cpu dq c .Machine (Or.inl rfl) c' hc a (a + 4)
    false _ _ _ hex)
  iframe Hi Hc Hclk Hp HP
  inext
  iintro Hc Hclk Hp HP
  iapply ht
  iframe Htail Hc Hclk Hp HP HΦ

private theorem boot_ok (z : BootGarb) : MConf.ok (GF := GF) (bootConfOf z) :=
  MConf.ok_allOff (bootConfOf z) (by unfold MConf.mok; simp only [bootConfOf_mstatus]; decide) z.pmpOff

private theorem addr_ok (z : BootGarb) : MConf.ok (GF := GF) (address z) :=
  MConf.ok_allOff (address z) (boot_ok (GF := GF) z).1 z.pmpOff

private theorem permit_ok [TorRam] (z : BootGarb) : MConf.ok (GF := GF) (permit z) :=
  MConf.ok_ent0 (permit z) (by
    unfold MConf.mok
    rw [show (permit z).mstatus = 0xa00000000 by rfl]
    decide) (pmpEnt0Ok_start z.pmpcfg z.pmpaddr)

private theorem mpp_ok [TorRam] (z : BootGarb) : MConf.ok (GF := GF) (mpp z) :=
  MConf.ok_ent0 (mpp z) (by
    unfold MConf.mok
    rw [show (mpp z).mstatus = 0xa00000800 by rfl]
    decide) (pmpEnt0Ok_start z.pmpcfg z.pmpaddr)

variable [StubWindow]

private theorem traps (z : BootGarb) (t old : Addr) :
    Stage (cpu := cpu) (GF := GF) (bootConfOf z) pc trapRows
      iprop(gpr cpu 5 dq t ∗ Register.mtvec ↦ᵣ[cpu] old)
      (bootConfOf z) 0x8000000c iprop(gpr cpu 5 dq vector ∗ Register.mtvec ↦ᵣ[cpu] vector) := by
  have h := boot_ok (GF := GF) z
  unfold trapRows
  refine step h ((execSpec_auipc cpu dq _ _ _ 0 5 (by decide) t).frame _) ?_
  refine step h ((execSpec_addi_same cpu dq _ _ _ 0x100 5 (by decide) pc).frame _) ?_
  refine step h (execSpec_csrw_mtvec cpu _ _ _ 5 (by decide) old vector (by decide)) ?_
  exact done _ _ _


private theorem pmp (z : BootGarb) :
    Stage (cpu := cpu) (GF := GF) (bootConfOf z) 0x8000000c pmpRows (gpr cpu 5 dq vector)
      (permit z) 0x80000020 (gpr cpu 5 dq 15) := by
  have h := boot_ok (GF := GF) z
  have ha := addr_ok (GF := GF) z
  unfold pmpRows
  refine step h (execSpec_li cpu dq _ _ _ 0xfff 5 (by decide) vector) ?_
  refine step h (execSpec_srli_same cpu dq _ _ _ 10 5 (by decide) 0xffffffffffffffff) ?_
  refine step (c' := address z) h
    (execSpec_csrw_pmpaddr0 cpu (bootConfOf z) _ _ 5 (by decide) z.pmpOff) ?_
  refine step ha (execSpec_li cpu dq _ _ _ 15 5 (by decide) 0x3fffffffffffff) ?_
  refine step (c' := permit z) ha
    (execSpec_csrw_pmpcfg0 cpu (address z) _ _ 5 (by decide) z.pmpOff) ?_
  exact done _ _ _

set_option maxHeartbeats 850000 in
private theorem configure (z : BootGarb) :
    Stage (cpu := cpu) (GF := GF) (permit z) 0x80000020 configRows (gpr cpu 5 dq 15)
      (jump z) 0x8000004c (gpr cpu 5 dq entryPC) := by
  have h := permit_ok (GF := GF) z
  have he : MConf.ok (GF := GF) (env z) := MConf.ok_same h rfl rfl rfl
  have hb : MConf.ok (GF := GF) (bare z) := MConf.ok_same he rfl rfl rfl
  have hm := mpp_ok (GF := GF) z
  have hw := execSpec_csrw_menvcfg (GF := GF) cpu (permit z) 0x80000028 0x8000002c 5 (by decide) menvcfgS (by decide) (by decide)
  rw [show menvcfgWrite (permit z).menvcfg menvcfgS = menvcfgS by
    change menvcfgWrite 0 menvcfgS = _
    decide +kernel] at hw
  have hs := execSpec_csrw_mstatus (GF := GF) cpu (bare z) 0x8000003c 0x80000040 5 (by decide) 0x800 (by decide)
  rw [show mstatusWrite (bare z).mstatus 0x800 = 0xa00000800 by
    change mstatusWrite 0xa00000000 0x800 = _
    decide +kernel] at hs
  have hp := execSpec_csrw_mepc (GF := GF) cpu (mpp z) 0x80000048 0x8000004c 5 (by decide) entryPC
  rw [show legalize_xepc entryPC = entryPC by decide +kernel] at hp
  unfold configRows
  refine step h (execSpec_li cpu dq _ _ _ 5 5 (by decide) 15) ?_
  refine step h (execSpec_slli_same cpu dq _ _ _ 61 5 (by decide) 5) ?_
  refine step (c' := env z) h hw ?_
  refine step he (execSpec_li cpu dq _ _ _ 0 5 (by decide) menvcfgS) ?_
  refine step (c' := bare z) he
    (execSpec_csrw_satp0 cpu (env z) _ _ 5 (by decide) (by
      change BitVec.extractLsb' 34 2 0xa00000000#64 = 2#2
      decide +kernel)) ?_
  refine step hb (execSpec_li cpu dq _ _ _ 1 5 (by decide) 0) ?_
  refine step hb (execSpec_slli_same cpu dq _ _ _ 11 5 (by decide) 1) ?_
  refine step (c' := mpp z) hb hs ?_
  refine step hm (execSpec_auipc cpu dq _ _ _ 0x200 5 (by decide) 0x800) ?_
  refine step hm (execSpec_addi_same cpu dq _ _ _ 0xfc0 5 (by decide) (KA._start + 0x40)) ?_
  refine step (c' := jump z) hm hp ?_
  exact done _ _ _

omit [StubWindow] in
private theorem jump_ok [TorRam] (z : BootGarb) : MConf.ok (GF := GF) (jump z) :=
  MConf.ok_same (mpp_ok z) rfl rfl rfl

private theorem hartArg (a : Args) (z : BootGarb) (a0 : Addr) :
    Stage (cpu := cpu) (GF := GF) (jump z) 0x8000004c a.hartRows (gpr cpu 10 dq a0)
      (jump z) 0x80000050 (gpr cpu 10 dq a.hid) := by
  unfold Args.hartRows
  refine step (P' := gpr cpu 10 dq a.hid) (jump_ok z) ?_ (done _ _ _) (hw := a.hartBase)
  rw [a.hartOp]
  exact execSpec_li cpu dq _ _ _ a.hartImm 10 (by decide) a0

private theorem dtbArg (a : Args) (z : BootGarb) (a1 : Addr) :
    Stage (cpu := cpu) (GF := GF) (jump z) 0x80000050 a.dtbRows (gpr cpu 11 dq a1)
      (jump z) 0x80000058 (gpr cpu 11 dq a.blob) := by
  have h := jump_ok (GF := GF) z
  let v := 0x80000050#64 + BitVec.signExtend 64 (a.upper ++ 0#12)
  unfold Args.dtbRows
  refine step (c' := jump z) (P' := gpr cpu 11 dq v) h ?_ ?_ (hw := a.highBase)
  · rw [a.highOp]
    exact execSpec_auipc cpu dq _ _ _ a.upper 11 (by decide) a1
  refine step h (execSpec_addi_same cpu dq _ _ _ 0xfb0 11 (by decide) v) ?_
  exact done _ _ _

omit [StubWindow] in
private theorem split_program (a : Args) :
    words (GF := GF) pc a.program ⊢ code pc trapRows ∗ code 0x8000000c pmpRows ∗
      code 0x80000020 configRows ∗ code 0x8000004c a.hartRows ∗ code 0x80000050 a.dtbRows ∗
      imgBytes 0x80000058 4 retRow.word := by
  unfold Args.program Args.rows code
  simp only [List.map_append, List.append_assoc]
  refine BI.Entails.trans (words_append _ _ _).1 (sep_mono_right ?_)
  refine BI.Entails.trans (words_append _ _ _).1 (sep_mono_right ?_)
  refine BI.Entails.trans (words_append _ _ _).1 (sep_mono_right ?_)
  refine BI.Entails.trans (words_append _ _ _).1 (sep_mono_right ?_)
  refine BI.Entails.trans (words_append _ _ _).1 (sep_mono_right ?_)
  exact sep_emp.1

private theorem toSupervisor (z : BootGarb) :
    imgBytes 0x80000058 4 retRow.word ∗ mConf cpu dq (jump z) ∗ clockCells cpu ∗
    pcIs cpu 0x80000058 ∗ Register.tcontrol ↦ᵣ[cpu] 0#64 ∗
    (sConf cpu dq (supervisor z) -∗ clockCells cpu -∗ pcIs cpu entryPC -∗
      Register.tcontrol ↦ᵣ[cpu] 0#64 -∗ wpLoop cpu) ⊢@{IProp GF} wpLoop cpu := by
  have h := execSpecP_mret (GF := GF) cpu (jump z) 0x80000058 0x8000005c
    (by change BitVec.extractLsb' 11 2 0xa00000800#64 = 1#2; decide +kernel)
    (by change BitVec.extractLsb' 39 1 0xa00000800#64 = 0#1; decide +kernel) 0
    (by change BitVec.extractLsb' 2 1 menvcfgS = 0#1; decide +kernel)
  rw [show (jump z).mepc &&& 0xfffffffffffffffe#64 = entryPC by
        change entryPC &&& 0xfffffffffffffffe#64 = entryPC; decide +kernel,
      show mretMstatus (jump z).mstatus = 0xa00000080 by
        change mretMstatus 0xa00000800 = _; decide +kernel,
      show mretTcontrol 0 = 0#64 by decide +kernel] at h
  have hi := retRow.instr (GF := GF) 0x80000058 (StubWindow.ram (by decide)) (by decide)
  rw [show retRow.rvc = false by rfl, show retRow.op.ast = instruction.MRET () by rfl] at hi
  iintro ⟨Hi, Hc, Hclk, Hp, Htc, HΦ⟩
  ihave Hi := hi $$ Hi
  iapply (wpLoop_m_instrPhys cpu dq (jump z) .Supervisor (Or.inr rfl)
    (supervisor z) (jump_ok z) 0x80000058 entryPC false _ _ _ h)
  iframe Hi Hc Hclk Hp Htc
  inext
  iexact HΦ

set_option maxHeartbeats 1800000 in
theorem run (cpu : CPU) (a : Args) (z : BootGarb) (r : RegMap) (old : Addr) :
    words (GF := GF) pc a.program ∗ mConf cpu dq (bootConfOf z) ∗ clockCells cpu ∗
    pcIs cpu pc ∗ gprFile cpu r ∗ Register.mtvec ↦ᵣ[cpu] old ∗ Register.tcontrol ↦ᵣ[cpu] 0#64 ∗
    (sConf cpu dq (supervisor z) -∗ clockCells cpu -∗ pcIs cpu entryPC -∗
      gprFile cpu (outRegsAt a.hid a.blob r) -∗ Register.mtvec ↦ᵣ[cpu] vector -∗
      Register.tcontrol ↦ᵣ[cpu] 0#64 -∗ wpLoop cpu) ⊢ wpLoop cpu := by
  let r1 := r.set 5 entryPC
  let r2 := r1.set 10 a.hid
  have ht := traps (cpu := cpu) (GF := GF) z (r 5) old
  have hp := pmp (cpu := cpu) (GF := GF) z
  have hcfg := configure (cpu := cpu) (GF := GF) z
  have hh := hartArg (cpu := cpu) (GF := GF) a z (r1 10)
  have hd := dtbArg (cpu := cpu) (GF := GF) a z (r2 11)
  unfold Stage at ht hp hcfg hh hd
  rw [show outRegsAt a.hid a.blob r = r2.set 11 a.blob by rfl]
  iintro ⟨Hcode, Hc, Hclk, Hpc, Hr, Hvec, Htc, HΦ⟩
  icases split_program a $$ Hcode with ⟨I0, I1, I2, I3, I4, I5⟩
  icases gprFile_acc cpu r 5 (by decide) $$ Hr with ⟨Ht, Hback⟩
  iapply ht
  iframe I0 Hc Hclk Hpc Ht Hvec
  iintro Hc Hclk Hpc ⟨Ht, Hvec⟩
  iapply hp
  iframe I1 Hc Hclk Hpc Ht
  iintro Hc Hclk Hpc Ht
  iapply hcfg
  iframe I2 Hc Hclk Hpc Ht
  iintro Hc Hclk Hpc Ht
  ihave Hr := Hback $$ %entryPC Ht
  icases gprFile_acc cpu r1 10 (by decide) $$ Hr with ⟨Ha, Hback⟩
  iapply hh
  iframe I3 Hc Hclk Hpc Ha
  iintro Hc Hclk Hpc Ha
  ihave Hr := Hback $$ %a.hid Ha
  icases gprFile_acc cpu r2 11 (by decide) $$ Hr with ⟨Ha, Hback⟩
  iapply hd
  iframe I4 Hc Hclk Hpc Ha
  iintro Hc Hclk Hpc Ha
  ihave Hr := Hback $$ %a.blob Ha
  iapply (toSupervisor (cpu := cpu) z)
  iframe I5 Hc Hclk Hpc Htc
  iintro Hc Hclk Hpc Htc
  iapply HΦ $$ Hc Hclk Hpc Hr Hvec Htc

def trapsAt (cpu : CPU) (f : RegFile) : IProp GF :=
  mTrapCells cpu (f .mtvec) (f .tcontrol) (f .mcause) (f .mtval) (f .mtval2) (f .mtinst)

/-- Split the reset register file only once. The continuation receives
the supervisor and trap registers after the actual MRET instruction. -/
theorem handoffAt [CurCtx] (cpu : CPU) (a : Args) (f : RegFile)
    (hs : Seed f) (hr : resetRegsRun cpu f) :
    words pc a.program ∗ regCellsNoPins (regName (GF := GF) cpu) f ∗ ctxTok cpu curCtx ∗
      (startCells cpu (landAt a.hid a.blob f) -∗
        trapsAt cpu (landAt a.hid a.blob f) -∗
        unusedRegs cpu f -∗ wpLoop cpu)
      ⊢@{IProp GF} wpLoop cpu := by
  let z := BootGarb.ofRegs f hr.2
  have h := run (GF := GF) cpu a z (handoffRegs f) (f .mtvec)
  have hc : bootConfOf z = MConf.ofRegs f := bootConfOf_resetRegsRun hr
  have hu : supervisor z = MConf.ofRegs (landAt a.hid a.blob f) := rfl
  rw [hc, hu] at h
  have hi := start_machine (GF := GF) hs hr
  unfold hartCells mTrapCells at hi
  rw [hr.1 .PC resetVector rfl, StubWindow.reset, hs.tc] at hi
  unfold startCells trapsAt mTrapCells
  rw [show landAt a.hid a.blob f .PC = entryPC by rfl, show landAt a.hid a.blob f .tlb = f .tlb by rfl,
    show landAt a.hid a.blob f .mtvec = vector by rfl, show landAt a.hid a.blob f .tcontrol = 0#64 from hs.tc,
    show landAt a.hid a.blob f .mcause = f .mcause by rfl, show landAt a.hid a.blob f .mtval = f .mtval by rfl,
    show landAt a.hid a.blob f .mtval2 = f .mtval2 by rfl, show landAt a.hid a.blob f .mtinst = f .mtinst by rfl]
  iintro ⟨Hcode, Hreg, HT, HΦ⟩
  iapply wpLoop_bupd
  imod hi $$ [Hreg HT] with ⟨⟨Hc, Hclk, Hp, HT, Htlb, Hr⟩, ⟨Hv, Htc, Hrest⟩, Hunused⟩
  · iframe Hreg HT
  imodintro
  iapply h
  iframe Hcode Hc Hclk Hp Hr Hv Htc
  iintro Hc Hclk Hp Hr Hv Htc
  ihave Hr := outRegs_landAt a.hid a.blob cpu f $$ Hr
  iapply HΦ $$ [Hc Hclk Hp HT Htlb Hr] [Hv Htc Hrest] Hunused
  · iframe Hc Hclk Hp HT Htlb Hr
  iframe Hv Htc Hrest

end M0.Reset
