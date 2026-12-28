import MachCSL.WpSmodeSatp
import MachCSL.WpSmodeCsr

/-! SATP reads before and after the switch to the high mapping. -/
namespace MachCSL
open LeanRV64D LeanRV64D.Functions Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem execSpecF_csrr_satp (cpu : CPU) (dq : DFrac) (c : MConf) (sie : Bool)
    (hok : SConfPhys (GF := GF) c sie) (pc npc : BitVec 64) (rd : BitVec 5)
    (hrd : rd ≠ 0#5) (r : RegMap) :
    execSpecPP (GF := GF) cpu dq .Supervisor c .Supervisor c
      (.CSRReg (0x180#12,.Regidx 0#5,.Regidx rd,.CSRRS)) pc npc npc
      (gprFile cpu r) (gprFile cpu (r.set rd c.satp)) := by
  intro Φ
  iintro ⟨HmConf,HPC,HnextPC,HF,HΦ⟩
  conf_cases HmConf
  obtain ⟨hpmp,hms,hpmm,hlpe⟩ := hok
  obtain ⟨hSIE,hMPRV,hSXL,hMXR,hTSR,hTVM,hFS,hXS,hVS,hSD,hMPP⟩ := hms
  unfold execute
  swp_run 300
  iapply swp_bind
  iapply swp_wX_file (hrd := hrd)
  iframe
  inext
  iintro HF
  swp_run 10
  conf_intro HmConf
  iapply HΦ $$ HmConf HPC HnextPC HF

end MachCSL
