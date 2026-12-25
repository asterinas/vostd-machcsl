import M0.ResetRows

/-! Execute the firmware in ordinary machine-mode cycles, using direct
physical fetches and the PMP configuration active at each instruction. -/

namespace M0.Reset
open MachCSL LeanRV64D LeanRV64D.Functions Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxRecDepth 32768
set_option maxHeartbeats 460000

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

private abbrev dq := DFrac.own 1

private def Stage (c : MConf) (a : Addr) (rs : List Row) (P : IProp GF)
    (d : MConf) (b : Addr) (Q : IProp GF) : Prop :=
  code a rs ∗ mConf hart dq c ∗ clockCells hart ∗ pcIs hart a ∗ P ∗
    (mConf hart dq d -∗ clockCells hart -∗ pcIs hart b -∗ Q -∗ wpLoop hart)
    ⊢ wpLoop hart

private theorem done (c : MConf) (a : Addr) (P : IProp GF) :
    Stage c a [] P c a P := by
  unfold Stage
  iintro ⟨_, Hc, Hclk, Hpc, HP, HΦ⟩
  iapply HΦ $$ Hc Hclk Hpc HP

private theorem step {c c' d : MConf} {a b : Addr} {i : Row} {rs : List Row}
    {P P' Q : IProp GF} (hc : MConf.ok (GF := GF) c)
    (hex : execSpec hart dq c c' i.op.ast a (a + 4) (a + 4) P P')
    (ht : Stage c' (a + 4) rs P' d b Q)
    (hram : inRam a 4 := by decide +kernel) (he : a.toNat % 2 = 0 := by decide +kernel)
    (hw : i.rvc = false := by rfl) :
    Stage c a (i :: rs) P d b Q := by
  have hi := i.instr (GF := GF) a hram he
  rw [hw] at hi
  unfold Stage code at ht ⊢
  rw [List.map_cons, words]
  iintro ⟨⟨Hi, Htail⟩, Hc, Hclk, Hp, HP, HΦ⟩
  ihave Hi := hi $$ Hi
  iapply (wpLoop_m_instrPhys hart dq c .Machine (Or.inl rfl) c' hc a (a + 4)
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

private theorem permit_ok (z : BootGarb) : MConf.ok (GF := GF) (permit z) :=
  MConf.ok_ent0 (permit z) (by
    unfold MConf.mok
    rw [show (permit z).mstatus = 0xa00000000 by rfl]
    decide) (pmpEnt0Ok_start z.pmpcfg z.pmpaddr)

private theorem mpp_ok (z : BootGarb) : MConf.ok (GF := GF) (mpp z) :=
  MConf.ok_ent0 (mpp z) (by
    unfold MConf.mok
    rw [show (mpp z).mstatus = 0xa00000800 by rfl]
    decide) (pmpEnt0Ok_start z.pmpcfg z.pmpaddr)

private theorem traps (z : BootGarb) (t old : Addr) :
    Stage (GF := GF) (bootConfOf z) pc trapRows
      iprop(gpr hart 5 dq t ∗ Register.mtvec ↦ᵣ[hart] old)
      (bootConfOf z) 0x8000000c iprop(gpr hart 5 dq vector ∗ Register.mtvec ↦ᵣ[hart] vector) := by
  have h := boot_ok (GF := GF) z
  unfold trapRows
  refine step h ((execSpec_auipc hart dq _ _ _ 0 5 (by decide) t).frame _) ?_
  refine step h ((execSpec_addi_same hart dq _ _ _ 0x100 5 (by decide) pc).frame _) ?_
  refine step h (execSpec_csrw_mtvec hart _ _ _ 5 (by decide) old vector (by decide)) ?_
  exact done _ _ _


private theorem pmp (z : BootGarb) :
    Stage (GF := GF) (bootConfOf z) 0x8000000c pmpRows (gpr hart 5 dq vector)
      (permit z) 0x80000020 (gpr hart 5 dq 15) := by
  have h := boot_ok (GF := GF) z
  have ha := addr_ok (GF := GF) z
  unfold pmpRows
  refine step h (execSpec_li hart dq _ _ _ 0xfff 5 (by decide) vector) ?_
  refine step h (execSpec_srli_same hart dq _ _ _ 10 5 (by decide) 0xffffffffffffffff) ?_
  refine step (c' := address z) h
    (execSpec_csrw_pmpaddr0 hart (bootConfOf z) _ _ 5 (by decide) z.pmpOff) ?_
  refine step ha (execSpec_li hart dq _ _ _ 15 5 (by decide) 0x3fffffffffffff) ?_
  refine step (c' := permit z) ha
    (execSpec_csrw_pmpcfg0 hart (address z) _ _ 5 (by decide) z.pmpOff) ?_
  exact done _ _ _

set_option maxHeartbeats 850000 in
private theorem configure (z : BootGarb) :
    Stage (GF := GF) (permit z) 0x80000020 configRows (gpr hart 5 dq 15)
      (jump z) 0x8000004c (gpr hart 5 dq entryPC) := by
  have h := permit_ok (GF := GF) z
  have he : MConf.ok (GF := GF) (env z) := MConf.ok_same h rfl rfl rfl
  have hb : MConf.ok (GF := GF) (bare z) := MConf.ok_same he rfl rfl rfl
  have hm := mpp_ok (GF := GF) z
  have hw := execSpec_csrw_menvcfg (GF := GF) hart (permit z) 0x80000028 0x8000002c 5 (by decide) menvcfgS (by decide) (by decide)
  rw [show menvcfgWrite (permit z).menvcfg menvcfgS = menvcfgS by
    change menvcfgWrite 0 menvcfgS = _
    decide +kernel] at hw
  have hs := execSpec_csrw_mstatus (GF := GF) hart (bare z) 0x8000003c 0x80000040 5 (by decide) 0x800 (by decide)
  rw [show mstatusWrite (bare z).mstatus 0x800 = 0xa00000800 by
    change mstatusWrite 0xa00000000 0x800 = _
    decide +kernel] at hs
  have hp := execSpec_csrw_mepc (GF := GF) hart (mpp z) 0x80000048 0x8000004c 5 (by decide) entryPC
  rw [show legalize_xepc entryPC = entryPC by decide +kernel] at hp
  unfold configRows
  refine step h (execSpec_li hart dq _ _ _ 5 5 (by decide) 15) ?_
  refine step h (execSpec_slli_same hart dq _ _ _ 61 5 (by decide) 5) ?_
  refine step (c' := env z) h hw ?_
  refine step he (execSpec_li hart dq _ _ _ 0 5 (by decide) menvcfgS) ?_
  refine step (c' := bare z) he
    (execSpec_csrw_satp0 hart (env z) _ _ 5 (by decide) (by
      change BitVec.extractLsb' 34 2 0xa00000000#64 = 2#2
      decide +kernel)) ?_
  refine step hb (execSpec_li hart dq _ _ _ 1 5 (by decide) 0) ?_
  refine step hb (execSpec_slli_same hart dq _ _ _ 11 5 (by decide) 1) ?_
  refine step (c' := mpp z) hb hs ?_
  refine step hm (execSpec_auipc hart dq _ _ _ 0x200 5 (by decide) 0x800) ?_
  refine step hm (execSpec_addi_same hart dq _ _ _ 0xfc0 5 (by decide) (KA._start + 0x40)) ?_
  refine step (c' := jump z) hm hp ?_
  exact done _ _ _

private theorem jump_ok (z : BootGarb) : MConf.ok (GF := GF) (jump z) :=
  MConf.ok_same (mpp_ok z) rfl rfl rfl

private theorem hartArg (z : BootGarb) (a0 : Addr) :
    Stage (GF := GF) (jump z) 0x8000004c hartRows (gpr hart 10 dq a0)
      (jump z) 0x80000050 (gpr hart 10 dq 0) := by
  unfold hartRows
  refine step (jump_ok z) (execSpec_li hart dq _ _ _ 0 10 (by decide) a0) ?_
  exact done _ _ _

private theorem dtbArg (z : BootGarb) (a1 : Addr) :
    Stage (GF := GF) (jump z) 0x80000050 dtbRows (gpr hart 11 dq a1)
      (jump z) 0x80000058 (gpr hart 11 dq dtb) := by
  have h := jump_ok (GF := GF) z
  unfold dtbRows
  refine step h (execSpec_auipc hart dq _ _ _ 0x7e00 11 (by decide) a1) ?_
  refine step h (execSpec_addi_same hart dq _ _ _ 0xfb0 11 (by decide) (dtb + 0x50)) ?_
  exact done _ _ _

private theorem split_program :
    words (GF := GF) pc program ⊢ code pc trapRows ∗ code 0x8000000c pmpRows ∗
      code 0x80000020 configRows ∗ code 0x8000004c hartRows ∗ code 0x80000050 dtbRows ∗
      imgBytes 0x80000058 4 retRow.word := by
  unfold program rows code
  simp only [List.map_append, List.append_assoc]
  refine BI.Entails.trans (words_append _ _ _).1 (sep_mono_right ?_)
  refine BI.Entails.trans (words_append _ _ _).1 (sep_mono_right ?_)
  refine BI.Entails.trans (words_append _ _ _).1 (sep_mono_right ?_)
  refine BI.Entails.trans (words_append _ _ _).1 (sep_mono_right ?_)
  refine BI.Entails.trans (words_append _ _ _).1 (sep_mono_right ?_)
  exact sep_emp.1

private theorem toSupervisor (z : BootGarb) :
    imgBytes 0x80000058 4 retRow.word ∗ mConf hart dq (jump z) ∗ clockCells hart ∗
    pcIs hart 0x80000058 ∗ Register.tcontrol ↦ᵣ[hart] 0#64 ∗
    (sConf hart dq (supervisor z) -∗ clockCells hart -∗ pcIs hart entryPC -∗
      Register.tcontrol ↦ᵣ[hart] 0#64 -∗ wpLoop hart) ⊢@{IProp GF} wpLoop hart := by
  have h := execSpecP_mret (GF := GF) hart (jump z) 0x80000058 0x8000005c
    (by change BitVec.extractLsb' 11 2 0xa00000800#64 = 1#2; decide +kernel)
    (by change BitVec.extractLsb' 39 1 0xa00000800#64 = 0#1; decide +kernel) 0
    (by change BitVec.extractLsb' 2 1 menvcfgS = 0#1; decide +kernel)
  rw [show (jump z).mepc &&& 0xfffffffffffffffe#64 = entryPC by
        change entryPC &&& 0xfffffffffffffffe#64 = entryPC; decide +kernel,
      show mretMstatus (jump z).mstatus = 0xa00000080 by
        change mretMstatus 0xa00000800 = _; decide +kernel,
      show mretTcontrol 0 = 0#64 by decide +kernel] at h
  have hi := retRow.instr (GF := GF) 0x80000058 (by decide) (by decide)
  rw [show retRow.rvc = false by rfl, show retRow.op.ast = instruction.MRET () by rfl] at hi
  iintro ⟨Hi, Hc, Hclk, Hp, Htc, HΦ⟩
  ihave Hi := hi $$ Hi
  iapply (wpLoop_m_instrPhys hart dq (jump z) .Supervisor (Or.inr rfl)
    (supervisor z) (jump_ok z) 0x80000058 entryPC false _ _ _ h)
  iframe Hi Hc Hclk Hp Htc
  inext
  iexact HΦ

set_option maxHeartbeats 1800000 in
theorem run (z : BootGarb) (r : RegMap) (old : Addr) :
    words (GF := GF) pc program ∗ mConf hart dq (bootConfOf z) ∗ clockCells hart ∗
    pcIs hart pc ∗ gprFile hart r ∗ Register.mtvec ↦ᵣ[hart] old ∗ Register.tcontrol ↦ᵣ[hart] 0#64 ∗
    (sConf hart dq (supervisor z) -∗ clockCells hart -∗ pcIs hart entryPC -∗
      gprFile hart (outRegs r) -∗ Register.mtvec ↦ᵣ[hart] vector -∗
      Register.tcontrol ↦ᵣ[hart] 0#64 -∗ wpLoop hart) ⊢ wpLoop hart := by
  let r1 := r.set 5 entryPC
  let r2 := r1.set 10 0
  have ht := traps (GF := GF) z (r 5) old
  have hp := pmp (GF := GF) z
  have hcfg := configure (GF := GF) z
  have hh := hartArg (GF := GF) z (r1 10)
  have hd := dtbArg (GF := GF) z (r2 11)
  unfold Stage at ht hp hcfg hh hd
  rw [show outRegs r = r2.set 11 dtb by rfl]
  iintro ⟨Hcode, Hc, Hclk, Hpc, Hr, Hvec, Htc, HΦ⟩
  icases split_program $$ Hcode with ⟨I0, I1, I2, I3, I4, I5⟩
  icases gprFile_acc hart r 5 (by decide) $$ Hr with ⟨Ht, Hback⟩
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
  icases gprFile_acc hart r1 10 (by decide) $$ Hr with ⟨Ha, Hback⟩
  iapply hh
  iframe I3 Hc Hclk Hpc Ha
  iintro Hc Hclk Hpc Ha
  ihave Hr := Hback $$ %(0 : Addr) Ha
  icases gprFile_acc hart r2 11 (by decide) $$ Hr with ⟨Ha, Hback⟩
  iapply hd
  iframe I4 Hc Hclk Hpc Ha
  iintro Hc Hclk Hpc Ha
  ihave Hr := Hback $$ %dtb Ha
  iapply (toSupervisor z)
  iframe I5 Hc Hclk Hpc Htc
  iintro Hc Hclk Hpc Htc
  iapply HΦ $$ Hc Hclk Hpc Hr Hvec Htc

end M0.Reset
