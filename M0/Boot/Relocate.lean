import M0.Boot.Paging.MappedLoop

/-! Relative PCs in the active high boot leaf. Four-byte instruction
windows include the upper half of a final compressed instruction. -/
namespace M0.Mapped
open MachCSL LeanRV64D Iris Iris.BI M0.Bare

structure CodeRange (base : Addr) (bytes : Nat) : Prop where
  aligned : base.toNat % 2 = 0
  lower : 0xffffffff80200000 ≤ base.toNat
  upper : base.toNat + bytes ≤ 0xffffffff80400000

instance (a : Addr) (n : Nat) : Decidable (CodeRange a n) :=
  decidable_of_iff (a.toNat % 2 = 0 ∧ 0xffffffff80200000 ≤ a.toNat ∧ a.toNat + n ≤ 0xffffffff80400000)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.aligned, h.lower, h.upper⟩⟩

variable [platform : Board] [BootWindow]

theorem CodeRange.atOffset {base : Addr} {bytes : Nat} (h : CodeRange base bytes)
    (n : Nat) (hn : n % 2 = 0) (hb : n + 4 ≤ bytes) :
    fetchOK (base + BitVec.ofNat 64 n) := by
  obtain ⟨ha, hl, hu⟩ := h
  refine ⟨BootWindow.ram ?_, ?_⟩ <;> simp [phys, RamBank.contains, RamBank.limit, kernelWindow] <;> omega

theorem CodeRange.start {base : Addr} {bytes : Nat} (h : CodeRange base bytes)
    (hb : 4 ≤ bytes) : fetchOK base := by
  simpa using h.atOffset 0 rfl hb

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- Permit a proof to name the next PC relative to a common base. The
equation keeps the decoded instruction length part of every step. -/
theorem stepAt {cpu : CPU} {c : MConf} {pc npc pc' pf : Addr} {P P' Q : IProp GF}
    {i : Row} {tail : Switch.Code} (hc : Config (GF := GF) c)
    (hexec : execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c
      i.op.ast pc npc pc' iprop(T cpu ∗ P) iprop(T cpu ∗ P'))
    (htail : path cpu c pc' P' tail pf Q) (hfetch : fetchOK pc)
    (hlen : i.npc pc = npc) :
    path cpu c pc P ((pc, i) :: tail) pf Q := by
  subst npc
  exact step hc hexec htail hfetch

end M0.Mapped
