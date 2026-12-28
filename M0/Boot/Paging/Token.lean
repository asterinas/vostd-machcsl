import MachCSL.Binary.Function
import M0.Boot.Paging.MappedAddr

/-! A bootstrap mapping may own different page-table words after a store.
Instruction and data accesses only require the two translation rules and
a way to borrow the current context token from that ownership. -/

namespace M0.Mapped
open MachCSL LeanRV64D Iris Iris.BI M0.Bare

variable [platform : Board]

def fetchOK (pc : Addr) : Prop :=
  inRam (phys pc) 4 ∧ pc.toNat % 2 = 0 ∧ (phys pc).toNat % 4 = pc.toNat % 4 ∧
  0xffffffff80200000 ≤ pc.toNat ∧ pc.toNat + 4 ≤ 0xffffffff80400000

instance (pc : Addr) : Decidable (fetchOK pc) := by unfold fetchOK; infer_instance

variable {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

structure Access (cpu : CPU) (c : MConf) (K : IProp GF) : Prop where
  token : K ⊢ ctxTok cpu curCtx ∗ (ctxTok cpu curCtx -∗ K)
  high : ∀ (va pa : Addr) (acc : MemoryAccessType mem_payload), kernelAccess acc →
    (0xffffffff80200000 ≤ va.toNat ∧ va.toNat < 0xffffffff80400000 ∧ phys va = pa) →
    transSpecA cpu c K va acc pa
  linear : ∀ (va pa : Addr) (acc : MemoryAccessType mem_payload), kernelAccess acc →
    (0xffff800000000000 ≤ va.toNat ∧ va.toNat < 0xffff808000000000 ∧ physLinear va = pa) →
    transSpecA cpu c K va acc pa

theorem Access.boot [BootWindow] (cpu : CPU) {c : MConf} (hc : Config (GF := GF) c) :
    Access cpu c (T (GF := GF) cpu) :=
  ⟨Mapped.token cpu, fun va pa a ha h => translate cpu hc va pa a ha h,
    fun va pa a ha h => translateLinear cpu hc va pa a ha h⟩

theorem Access.stepChange [TorRam] {U : IProp GF} {cpu : CPU} {c : MConf} {K : IProp GF}
    (access : Access cpu c K) {pc pc' pf : Addr} {P P' Q : IProp GF}
    {i : Row} {tail : Switch.Code} (hc : Config (GF := GF) c)
    (hexec : execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c
      i.op.ast pc (i.npc pc) pc' iprop(K ∗ P) iprop(U ∗ P'))
    (htail : Binary.path phys U cpu c pc' P' tail pf Q) (hfetch : fetchOK pc) :
    Binary.transition phys K U cpu c pc P ((pc, i) :: tail) pf Q := by
  obtain ⟨hr, ha, hal, hl, hu⟩ := hfetch
  apply Binary.stepChange hc.hok.1 hc.hmie hc.he hr ha hal _ _ hexec htail
  · exact access.high _ _ (.InstructionFetch ()) (Or.inl rfl) ⟨hl, by omega, rfl⟩
  · apply access.high _ _ (.InstructionFetch ()) (Or.inl rfl)
    have he : phys (pc + 2) = phys pc + 2 := by
      simp only [phys, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rw [BitVec.add_comm (2 : Addr)]
    refine ⟨?_, ?_, he⟩ <;> simp <;> omega

theorem Access.step [TorRam] {cpu : CPU} {c : MConf} {K : IProp GF}
    (access : Access cpu c K) {pc pc' pf : Addr} {P P' Q : IProp GF}
    {i : Row} {tail : Switch.Code} (hc : Config (GF := GF) c)
    (hexec : execSpecPP cpu (DFrac.own 1) .Supervisor c .Supervisor c
      i.op.ast pc (i.npc pc) pc' iprop(K ∗ P) iprop(K ∗ P'))
    (htail : Binary.path phys K cpu c pc' P' tail pf Q) (hfetch : fetchOK pc) :
    Binary.path phys K cpu c pc P ((pc, i) :: tail) pf Q :=
  access.stepChange hc hexec htail hfetch

end M0.Mapped
