import M0.Layout.Reference
import M0.Boot.Firmware.SbiRows
import MachCSL.WpSmodeEcall
import MachCSL.WpMmodePhys
import MachCSL.WpMmode
import MachCSL.WpMmodeAlu
import MachCSL.WpPmpTor
import MachCSL.WpSmodeTrapCsr

/-! The machine-mode side of the SBI boundary. A verified five-instruction
test handler returns -2 (unsupported). It does not perform I/O. Its bytes
are separate from the OSTD ELF and are needed only for that instance. -/

namespace M0.Sbi
open MachCSL LeanRV64D LeanRV64D.Functions Iris Iris.BI Iris.ProofMode M0.Bare

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def vector : Addr := 0x80000000

def post (c : MConf) (pc : Addr) : MConf :=
  { c with mstatus := 0xa00000080, mepc := pc + 4 }

def resultRegs (r : RegMap) (err value : Addr) : RegMap := (r.set 11 value).set 10 err

/-- The supervisor may be on either side of the first MRET. The trap
itself sets MPP to S and clears MPIE on both entries. -/
structure Ready (c : MConf) : Prop where
  ms : ecallMstatus c.mstatus = 0xa00000800
  env : c.menvcfg = menvcfgS
  pmp : pmpEnt0Ok c.pmpcfg c.pmpaddr
  delegate : c.medeleg.getLsbD 9 = false

theorem Ready.postReady {c : MConf} (h : Ready c) (pc : Addr) : Ready (post c pc) :=
  ⟨show ecallMstatus 0xa00000080 = 0xa00000800 by decide +kernel, h.env, h.pmp, h.delegate⟩

section
variable [platform : Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

/-- The same five words can reside at a separate machine vector
when the reset address is occupied by firmware. -/
def fallbackAt (vec : Addr) : IProp GF := iprop%
  imgBytes vec 4 0x34102573 ∗ imgBytes (vec + 4) 4 0x00450513 ∗
  imgBytes (vec + 4 + 4) 4 0x34151073 ∗ imgBytes (vec + 4 + 4 + 4) 4 0xffe00513 ∗
  imgBytes (vec + 4 + 4 + 4 + 4) 4 0x30200073

def fallbackCode : IProp GF := iprop%
  imgBytes 0x80000000 4 0x34102573 ∗ imgBytes 0x80000004 4 0x00450513 ∗
  imgBytes 0x80000008 4 0x34151073 ∗ imgBytes 0x8000000c 4 0xffe00513 ∗
  imgBytes 0x80000010 4 0x30200073

/-- The caller owns the trap handler at the direct-mode vector. The
contract quantifies over both return registers, including errors. The
supervisor resources and all other GPRs are preserved by framing. -/
def Service (cpu : CPU) (vec : Addr) (F : IProp GF) : Prop :=
  ∀ (c : MConf) (pc : Addr) (r : RegMap), Ready c → pc.toNat % 2 = 0 →
    r.get 17 = 0x4442434e → r.get 16 = 2 → (r.get 10).toNat < 256 →
    mConf cpu (DFrac.own 1) (ecallConf c pc) ∗ clockCells cpu ∗ pcIs cpu vec ∗
    mTrapCells cpu vec 0 9 0 0 0 ∗ gprFile cpu r ∗ F ∗
    (∀ err value, sConf cpu (DFrac.own 1) (post c pc) -∗ clockCells cpu -∗ pcIs cpu (pc + 4) -∗
      mTrapCells cpu vec 0 9 0 0 0 -∗ gprFile cpu (resultRegs r err value) -∗ F -∗ wpLoop cpu)
    ⊢ wpLoop cpu

local macro "firmware_addr" : tactic =>
  `(tactic| (have := ramLimit_lt; simp [inRam, ramEnd, BitVec.add_assoc] at *; omega))

private theorem code (vec : Addr) (hram : inRam vec 20) (he : vec.toNat % 2 = 0) :
    fallbackAt (GF := GF) vec ⊢
      instrX vec vec false (.CSRReg (0x341#12, .Regidx 0#5, .Regidx 10, .CSRRS)) ∗
      instrX (vec + 4) (vec + 4) false (.ITYPE (4#12, .Regidx 10, .Regidx 10, .ADDI)) ∗
      instrX (vec + 4 + 4) (vec + 4 + 4) false (.CSRReg (0x341#12, .Regidx 10, .Regidx 0#5, .CSRRW)) ∗
      instrX (vec + 4 + 4 + 4) (vec + 4 + 4 + 4) false (.ITYPE (0xffe#12, .Regidx 0#5, .Regidx 10, .ADDI)) ∗
      instrX (vec + 4 + 4 + 4 + 4) (vec + 4 + 4 + 4 + 4) false (.MRET ()) := by
  unfold fallbackAt
  iintro ⟨Ha, Hb, Hc, Hd, He⟩
  isplitl [Ha]
  · exact (base 0x34102573 (.explicit (.CSRReg (0x341#12, .Regidx 0#5, .Regidx 10, .CSRRS)))).instr
      vec (by firmware_addr) (by firmware_addr)
  isplitl [Hb]
  · exact (base 0x00450513 (.addi 10 10 4)).instr (vec + 4) (by firmware_addr) (by firmware_addr)
  isplitl [Hc]
  · exact (base 0x34151073 (.explicit (.CSRReg (0x341#12, .Regidx 10, .Regidx 0#5, .CSRRW)))).instr
      (vec + 4 + 4) (by firmware_addr) (by firmware_addr)
  isplitl [Hd]
  · exact (base 0xffe00513 (.addi 10 0 0xffe)).instr (vec + 4 + 4 + 4) (by firmware_addr) (by firmware_addr)
  exact (base 0x30200073 (.explicit (.MRET ()))).instr (vec + 4 + 4 + 4 + 4) (by firmware_addr) (by firmware_addr)

instance fallbackAt_persistent (vec : Addr) : Persistent (fallbackAt (GF := GF) vec) := by
  unfold fallbackAt
  infer_instance

instance fallback_persistent : Persistent (fallbackCode (GF := GF)) := by
  unfold fallbackCode
  infer_instance

private theorem legal_pc (pc : Addr) (h : pc.toNat % 2 = 0) : legalize_xepc pc = pc := by
  simp only [legalize_xepc, LeanRV64D.Functions.hartSupports_Ext_Zca, ite_true, update_bit0_eq,
    and_lsb0_of_even pc h]

/-- The machine program reads MEPC, advances it by four bytes, writes
it back, sets a0 to -2, and returns via MRET. No firmware step is
assumed for this witness of the service contract. -/
theorem fallback_service_at [TorRam] (cpu : CPU) (vec : Addr) (hram : inRam vec 20)
    (he : vec.toNat % 2 = 0) : Service cpu vec (fallbackAt (GF := GF) vec) := by
  intro c pc r hc heven _ _ _
  let m := ecallConf c pc
  let n := { m with mepc := pc + 4 }
  have hm : m.mstatus = 0xa00000800#64 := hc.ms
  have hmok : MConf.ok (GF := GF) m :=
    MConf.ok_ent0 m (by unfold MConf.mok; rw [hm]; decide +kernel) hc.pmp
  have hnok : MConf.ok (GF := GF) n := MConf.ok_same hmok rfl rfl rfl
  have hn : n.mstatus = 0xa00000800#64 := hm
  have hmepc : m.mepc &&& 0xfffffffffffffffe#64 = pc := and_lsb0_of_even pc heven
  have hnext : (pc + 4).toNat % 2 = 0 := by simp; omega
  have hnepc : n.mepc &&& 0xfffffffffffffffe#64 = pc + 4 := and_lsb0_of_even _ hnext
  have hret : { n with mstatus := mretMstatus n.mstatus } = post c pc := by
    rw [hn, show mretMstatus 0xa00000800#64 = 0xa00000080 by decide +kernel]
    rfl
  let dq := DFrac.own 1
  have h0 := execSpec_csrr_mepc (GF := GF) cpu dq m vec (vec + 4) 10 (by decide) (r 10)
  rw [hmepc] at h0
  have h1 := execSpec_addi_same (GF := GF) cpu dq m (vec + 4) (vec + 4 + 4) 4#12 10 (by decide) pc
  rw [show BitVec.signExtend 64 4#12 = 4 by decide] at h1
  have h2 := execSpec_csrw_mepc (GF := GF) cpu m (vec + 4 + 4) (vec + 4 + 4 + 4) 10 (by decide) (pc + 4)
  rw [legal_pc _ hnext] at h2
  have h3 := execSpec_li (GF := GF) cpu dq n (vec + 4 + 4 + 4) (vec + 4 + 4 + 4 + 4) 0xffe#12 10 (by decide) (pc + 4)
  rw [show BitVec.signExtend 64 0xffe#12 = 0xfffffffffffffffe by decide] at h3
  have h4 := execSpecP_mret (GF := GF) cpu n (vec + 4 + 4 + 4 + 4) (vec + 4 + 4 + 4 + 4 + 4)
    (by rw [hn]; decide) (by rw [hn]; decide) 0
    (by rw [show n.menvcfg = menvcfgS from hc.env]; decide)
  rw [hnepc, hret, show mretTcontrol 0 = 0 by decide +kernel] at h4
  unfold mTrapCells
  iintro ⟨Hc, Hclk, Hp, ⟨Hvec, Htc, Hcause, Hv, Hv2, Hinst⟩, Hr, #Hcode, HΦ⟩
  icases code vec hram he $$ Hcode with ⟨#I0, #I1, #I2, #I3, #I4⟩
  icases gprFile_acc cpu r 10 (by decide) $$ Hr with ⟨Hreg, Hback⟩
  iapply (wpLoop_m_instrPhys cpu dq m .Machine (Or.inl rfl) m hmok vec (vec + 4)
    false _ _ _ h0)
  iframe I0 Hc Hclk Hp Hreg
  inext
  iintro Hc Hclk Hp Hreg
  iapply (wpLoop_m_instrPhys cpu dq m .Machine (Or.inl rfl) m hmok (vec + 4) (vec + 4 + 4)
    false _ _ _ h1)
  iframe I1 Hc Hclk Hp Hreg
  inext
  iintro Hc Hclk Hp Hreg
  iapply (wpLoop_m_instrPhys cpu dq m .Machine (Or.inl rfl) n hmok (vec + 4 + 4) (vec + 4 + 4 + 4)
    false _ _ _ h2)
  iframe I2 Hc Hclk Hp Hreg
  inext
  iintro Hc Hclk Hp Hreg
  iapply (wpLoop_m_instrPhys cpu dq n .Machine (Or.inl rfl) n hnok (vec + 4 + 4 + 4) (vec + 4 + 4 + 4 + 4)
    false _ _ _ h3)
  iframe I3 Hc Hclk Hp Hreg
  inext
  iintro Hc Hclk Hp Hreg
  iapply (wpLoop_m_instrPhys cpu dq n .Supervisor (Or.inr rfl) (post c pc) hnok (vec + 4 + 4 + 4 + 4) (pc + 4)
    false _ _ _ h4)
  iframe I4 Hc Hclk Hp Htc
  inext
  iintro Hc Hclk Hp Htc
  iapply HΦ $$ %(0xfffffffffffffffe : Addr) %(r 11) Hc Hclk Hp
    [Hvec Htc Hcause Hv Hv2 Hinst] [Hback Hreg] Hcode
  · iframe Hvec Htc Hcause Hv Hv2 Hinst
  unfold resultRegs
  rw [RegMap.set_self]
  iapply Hback $$ Hreg

end

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem fallback_service (cpu : CPU) : Service cpu vector (fallbackCode (GF := GF)) :=
  fallback_service_at cpu vector (by decide) (by decide)

end M0.Sbi
