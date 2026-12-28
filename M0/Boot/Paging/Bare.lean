import M0.Runtime.Window
import M0.Boot.Bootstrap
import MachCSL.Binary.Decode
import MachCSL.WpSmodeSatpU
import MachCSL.WpSmodeRules
import MachCSL.DecodeBridge

/-! Supervisor instruction sequences before the first SATP write.
The certificate names operands, not a replacement decoder. Each row must
pass both Sail decoders and the corresponding MachCSL execution rule. -/

namespace M0.Bare

open MachCSL LeanRV64D LeanRV64D.Functions Iris Iris.BI Iris.ProofMode

variable [platform : Board]

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Bare translation needs no claim about the page table
that the kernel has yet to install. Preserve the caller's resources. -/
theorem translation (cpu : CPU) (c : MConf) (hc : SConfBare (GF := GF) c false)
    (T : IProp GF) (va : BitVec 64) (acc : MemoryAccessType mem_payload)
    (hacc : kernelAccess acc) : transSpecA cpu c T va acc va := by
  intro Φ
  iintro ⟨Hc, HT, HΦ⟩
  conf_cases Hc
  have hc0 := hc
  obtain ⟨⟨hpmp, hms, hpmm, hlpe⟩, hmode⟩ := hc
  obtain ⟨hSIE, hMPRV, hSXL, hMXR, hTSR, hTVM, hFS, hXS, hVS, hSD, hMPP⟩ := hms
  unfold translateAddr
  rw [is_shadow_stack_access_kernel acc hacc]
  swp_run 40
  conf_intro Hc
  iapply swp_bind
  iapply (swp_translationMode_bare cpu (DFrac.own 1) c false hc0)
  iframe Hc
  inext
  iintro Hc
  conf_cases Hc
  swp_run 80
  conf_intro Hc
  iapply swp_bind
  iapply (swp_translationMode_bare cpu (DFrac.own 1) c false hc0)
  iframe Hc
  inext
  iintro Hc
  conf_cases Hc
  swp_run 80
  conf_intro Hc
  iapply HΦ $$ Hc HT

export MachCSL.Binary (Reg Addr Op Row base short checks writes finalRegs finalPC)

variable [CurCtx]

/-- Full ownership of the five distinct targets. Before the stores their
values are taken from the ELF including any zero-filled tail. -/
def cells (value : Addr → BitVec 64 → BitVec 64) : Stores → IProp GF
  | [] => iprop(emp)
  | (a, w) :: xs => iprop(bytesPointsTo a 8 (DFrac.own 1) (value a w) ∗ cells value xs)

def before (img : Image) (a : Addr) (_ : BitVec 64) := img.pte [] a
def after (_ : Addr) (w : BitVec 64) := w

theorem execute_op [TorRam] (img : Image) (cpu : CPU) (c : MConf)
    (hc : SConfBare (GF := GF) c false) (pc npc : Addr) (r : RegMap)
    (op : Op) (hv : op.valid pc r) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c op.ast pc npc npc
      iprop(ctxTok cpu curCtx ∗ gprFile cpu r ∗ cells (before img) (op.writes r))
      iprop(ctxTok cpu curCtx ∗ gprFile cpu (op.next pc r) ∗ cells after (op.writes r)) := by
  cases op with
  | explicit _ => exact False.elim hv
  | sd s t =>
    obtain ⟨hram, hal⟩ := hv
    have hz : r.get s + BitVec.signExtend 64 0#12 = r.get s := by
      rw [show BitVec.signExtend 64 0#12 = 0#64 by rfl, BitVec.add_zero]
    have h := execSpecF_sdX_tier (GF := GF) (tier := .bare) cpu c false 0 hc iprop(emp)
      pc npc 0#12 s t r (r.get s) (img.pte [] (r.get s)) (by rw [hz]; exact hal) hram hal
      (by rw [hz]; exact translation cpu c hc _ _ _ (Or.inr (Or.inr (Or.inl rfl))))
    simp only [MachCSL.Binary.Op.writes, MachCSL.Binary.Op.next, MachCSL.Binary.Op.ast, cells, before, after]
    intro Φ
    iintro ⟨Hc, Hp, Hn, ⟨HT, HR, Hw, _⟩, HΦ⟩
    iapply (h Φ)
    iframe Hc Hp Hn HT HR Hw
    inext
    iintro Hc Hp Hn ⟨_, HT, HR, Hw⟩
    iapply HΦ $$ Hc Hp Hn [HT HR Hw]
    iframe HT HR Hw
  | branch b s t i =>
    obtain ⟨hs, ht, hb⟩ := hv
    have h := execSpecF_btype (GF := GF) cpu (DFrac.own 1) c pc npc i s t hs b r ht
    rw [hb, ite_eq_right (by decide)] at h
    exact (h.frame iprop(emp)).frameL _
  | auipc d i => exact ((execSpecF_auipc cpu _ c pc npc i d hv r).frame iprop(emp)).frameL _
  | lui d i => exact ((execSpecF_lui cpu _ c pc npc i d hv r).frame iprop(emp)).frameL _
  | addi d s i => exact ((execSpecF_addi cpu _ c pc npc i d s hv r).frame iprop(emp)).frameL _
  | ori d s i => exact ((execSpecF_ori cpu _ c pc npc i d s hv r).frame iprop(emp)).frameL _
  | slli d s i => exact ((execSpecF_slli cpu _ c pc npc i d s hv r).frame iprop(emp)).frameL _
  | srli d s i => exact ((execSpecF_srli cpu _ c pc npc i d s hv r).frame iprop(emp)).frameL _
  | add d s t => exact ((execSpecF_add cpu _ c pc npc d s t hv r).frame iprop(emp)).frameL _
  | sub d s t => exact ((execSpecF_sub cpu _ c pc npc d s t hv r).frame iprop(emp)).frameL _
  | and d s t => exact ((execSpecF_and cpu _ c pc npc d s t hv r).frame iprop(emp)).frameL _

end M0.Bare
