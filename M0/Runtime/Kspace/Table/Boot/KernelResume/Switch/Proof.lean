import M0.Runtime.Kspace.Table.Boot.KernelResume.Switch.Spec
import MachCSL.UTranslate

/-! The encoded CSRRW discards the old SATP and installs the Sv48
root from a0. Its write does not perform an implicit TLB flush. -/
namespace M0.Runtime.Kspace.Table.Boot.KernelResume.Switch
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped Allocation Metadata Metadata.Borrow
open Iris Iris.BI Iris.ProofMode
open Activate (satpPC)

set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]
    {cfg : MConf} {root : BitVec 44} {s : State}

theorem configured (hc : Config (GF := GF) cfg) (root : BitVec 44) :
    Configured (GF := GF) (installed cfg root) root := by
  obtain ⟨mode,asid⟩ := utrSatpOk_satp .sv48 root
  exact ⟨⟨hc.hok.1,mode,asid,utrRoot_satp .sv48 root,hc.hok.2.2.2.2⟩,hc.hmie,hc.he⟩

variable [CurCtx] [BootWindow] {K : IProp GF}

theorem valid (cpu : CPU) (hc : Config (GF := GF) cfg) (access : Access cpu cfg K)
    (value : s.regs.get 10 = PagingMode.sv48.satp root) :
    contract cpu K cfg s root := by
  have op : row.op.ast = .CSRReg (0x180#12,.Regidx 10,.Regidx 0#5,.CSRRW) := by rfl
  have dest : row.npc satpPC = fencePC := by rfl
  have first := PagingMode.sv48.execSpecF_csrw_satp (GF := GF) cpu cfg false hc.hok.1
    satpPC (row.npc satpPC) 10 s.regs root value
  rw [← op] at first
  have exec : execSpecPP cpu (.own 1) .Supervisor cfg .Supervisor (installed cfg root)
      row.op.ast satpPC (row.npc satpPC) fencePC iprop(K ∗ s.own cpu) iprop(K ∗ s.own cpu) := by
    rw [← dest]
    exact (first.frame (Early.owns s.mem)).frameL K
  have h1 : transSpecX cpu cfg K satpPC (phys satpPC) :=
    access.high _ _ (.InstructionFetch ()) (.inl rfl) (by decide +kernel)
  have h2 : transSpecX cpu cfg K (satpPC+2) (phys satpPC+2) :=
    access.high _ _ (.InstructionFetch ()) (.inl rfl) (by decide +kernel)
  have fetch : Mapped.fetchOK satpPC := ⟨BootWindow.ram (by decide +kernel),by decide +kernel⟩
  intro img ok
  rw [rows,Binary.codeOK,Bool.and_eq_true,beq_iff_eq] at ok
  rw [rows,Binary.windows]
  unfold Binary.resumeAt
  iintro ⟨⟨Hw,_⟩, Hc, Hclk, Hp, HT, HP, HΦ⟩
  iapply (wpLoop_sT_instr cpu cfg (installed cfg root) hc.hok.1 hc.hmie hc.he
    .Supervisor (Or.inl rfl) satpPC (phys satpPC) fencePC row.rvc row.op.ast
    K (s.own cpu) _ h1 h2 exec)
  iframe Hc Hclk Hp HT HP
  isplitl [Hw]
  · iapply (Binary.text_instr img satpPC (phys satpPC) row ok.1 fetch.1 fetch.2.1 fetch.2.2.1)
    iexact Hw
  inext
  iintro Hc Hclk Hp ⟨HT,HP⟩
  iapply HΦ $$ Hc Hclk Hp HT HP

end M0.Runtime.Kspace.Table.Boot.KernelResume.Switch
