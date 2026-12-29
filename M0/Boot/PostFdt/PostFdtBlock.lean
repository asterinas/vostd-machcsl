import M0.Boot.PostFdt.PostFdtActions
import M0.Boot.Paging.Token
import MachCSL.WpSmodeTail

/-! Soundness of mapped block certificates. The final result is an
ordinary `Mapped.path` over the very same code used by ELF validation. -/

namespace M0.Mapped

open MachCSL LeanRV64D Iris Iris.BI Iris.ProofMode M0.Bare
open MachCSL.Block

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable [platform : Board] [BootWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

omit [BootWindow] in
theorem Access.dataTranslation {cpu : CPU} {c : MConf} {K : IProp GF} (access : Access cpu c K)
    (va : Addr) (h : covered va)
    (a : MemoryAccessType mem_payload) (ha : kernelAccess a) :
    transSpecA cpu c K va a (dataPA va) := by
  rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · exact access.high _ _ a ha ⟨hl, hu, by simp only [dataPA, hl, ↓reduceIte]⟩
  · exact access.linear _ _ a ha
      ⟨hl, hu, by unfold dataPA; rw [ite_eq_right (by omega)]⟩

omit [BootWindow] in
private theorem simpleStep (cpu : CPU) (c : MConf) (K : IProp GF) (pc npc : Addr)
    (r : RegMap) (xs : Slots) (op : Bare.Op) (pf : Addr) (t : State)
    (h : computeSimple pc npc r xs op = some (pf, t)) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c op.ast pc npc pf
      iprop(K ∗ State.own cpu ⟨r, xs⟩) iprop(K ∗ t.own cpu) := by
  cases op with
  | explicit _ | sd _ _ => contradiction
  | branch b s u i =>
    rw [computeSimple, withWord_eq, withWord_eq] at h
    split at h <;> try contradiction
    rename_i hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_btype cpu _ c pc npc i s u hb.1 b r hb.2)
  | auipc d i =>
    rw [computeSimple] at h
    split at h <;> try contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_auipc cpu _ c pc npc i d hd r)
  | lui d i =>
    rw [computeSimple] at h
    split at h <;> try contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_lui cpu _ c pc npc i d hd r)
  | addi d s i =>
    rw [computeSimple, applyWord_eq] at h
    split at h <;> try contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_addi cpu _ c pc npc i d s hd r)
  | ori d s i =>
    rw [computeSimple, applyWord_eq] at h
    split at h <;> try contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_ori cpu _ c pc npc i d s hd r)
  | slli d s i =>
    rw [computeSimple, withWord_eq] at h
    split at h <;> try contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_slli cpu _ c pc npc i d s hd r)
  | srli d s i =>
    rw [computeSimple, withWord_eq] at h
    split at h <;> try contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_srli cpu _ c pc npc i d s hd r)
  | add d s u =>
    rw [computeSimple, applyWord_eq] at h
    split at h <;> try contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_add cpu _ c pc npc d s u hd r)
  | sub d s u =>
    rw [computeSimple, applyWord_eq] at h
    split at h <;> try contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_sub cpu _ c pc npc d s u hd r)
  | and d s u =>
    rw [computeSimple, applyWord_eq] at h
    split at h <;> try contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_and cpu _ c pc npc d s u hd r)

theorem Action.soundWith {bank : RamBank} (within : bank.Within machine.ram)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    {K : IProp GF} (access : Access cpu c K)
    (pc npc : Addr) (r : RegMap) (xs : Slots) (a : Action) (pf : Addr) (t : State)
    (h : a.compute pc npc r xs bank = some (pf, t)) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c a.ast pc npc pf
      iprop(K ∗ State.own cpu ⟨r, xs⟩) iprop(K ∗ t.own cpu) := by
  cases a with
  | simple op => exact simpleStep cpu c K pc npc r xs op pf t h
  | andi d s i =>
    rw [compute, applyWord_eq, checkedWrite] at h
    split at h <;> try contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_andi cpu _ c pc npc i d s hd r)
  | xor d s u =>
    rw [compute, applyWord_eq, checkedWrite] at h
    split at h <;> try contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_xor cpu _ c pc npc d s u hd r)
  | or d s u =>
    rw [compute, applyWord_eq, checkedWrite] at h
    split at h <;> try contradiction
    rename_i hd
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact keep _ _ (execSpecF_or cpu _ c pc npc d s u hd r)
  | jalr d s i =>
    simp only [compute, withWord_eq] at h
    split at h
    · next hd =>
        subst d
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact keep _ _ (execSpecF_tail cpu _ c false hc.hok.1 pc npc i s r)
    · next hd =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact keep _ _ (execSpecF_jalrImm cpu _ c false hc.hok.1 pc npc i s d hd r)
  | fence fm pred succ s d =>
    rw [compute] at h
    split at h <;> try contradiction
    rename_i hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rcases hf with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact keep _ _ (execSpecF_fence_r_rw cpu _ c false hc.hok.1 hc.he pc npc s d r)
    · exact keep _ _ (execSpecF_fence_rw_w cpu _ c false hc.hok.1 hc.he pc npc s d r)
  | ld d s i =>
    simp only [compute, withWord_eq] at h
    split at h <;> try contradiction
    rename_i hok
    obtain ⟨hd, ha, hv, hr, hp⟩ := hok
    obtain ⟨v, hl, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hload := execSpecF_ldMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc i d s hd r _ (.own 1) v hv (within.contains hr) hp
      (access.dataTranslation _ ha _ (Or.inr (Or.inl rfl)))
    have h' := Block.update hl hload
    rw [Block.replace_same hl] at h'
    exact h'
  | sd s u i =>
    simp only [compute, withWord_eq] at h
    split at h <;> try contradiction
    rename_i hok
    obtain ⟨ha, hv, hr, hp⟩ := hok
    obtain ⟨v, hl, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact Block.update hl (execSpecF_sdMapped cpu c false KA.rootPPN hc.hok K access.token
      pc npc i s u r _ v hv (within.contains hr) hp
      (access.dataTranslation _ ha _ (Or.inr (Or.inr (Or.inl rfl)))))

theorem Action.sound {bank : RamBank} (within : bank.Within machine.ram)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (pc npc : Addr) (r : RegMap) (xs : Slots) (a : Action) (pf : Addr) (t : State)
    (h : a.compute pc npc r xs bank = some (pf, t)) :
    execSpecPP (GF := GF) cpu (DFrac.own 1) .Supervisor c .Supervisor c a.ast pc npc pf
      iprop(T cpu ∗ State.own cpu ⟨r, xs⟩) iprop(T cpu ∗ t.own cpu) :=
  a.soundWith within cpu c hc (Access.boot cpu hc) pc npc r xs pf t h

theorem certifyWith {bank : RamBank} (within : bank.Within machine.ram)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    {K : IProp GF} (access : Access cpu c K)
    (pc : Addr) (s : State) (code : Switch.Code) (pf : Addr) (t : State)
    (h : run pc s code bank = some (pf, t) := by rfl) :
    Binary.path phys K cpu c pc (s.own cpu) code pf (t.own cpu) := by
  induction code generalizing pc s with
  | nil =>
    rw [run] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Binary.done cpu c pc _
  | cons row rest ih =>
    obtain ⟨p, i⟩ := row
    rw [run, withWord_eq] at h
    split at h <;> try contradiction
    rename_i hr
    obtain ⟨rfl, hf⟩ := hr
    obtain ⟨⟨q, u⟩, hs, ht⟩ := Option.bind_eq_some_iff.mp h
    have he := (recover i.op).val.soundWith within cpu c hc access pc (i.npc pc) s.regs s.slots q u hs
    rw [(recover i.op).property] at he
    exact access.step hc he (ih q u ht) (hf.start (by decide))

theorem certifyIn {bank : RamBank} (within : bank.Within machine.ram)
    (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (pc : Addr) (s : State) (code : Switch.Code) (pf : Addr) (t : State)
    (h : run pc s code bank = some (pf, t) := by rfl) :
    path (GF := GF) cpu c pc (s.own cpu) code pf (t.own cpu) :=
  certifyWith within cpu c hc (Access.boot cpu hc) pc s code pf t h

theorem certify (cpu : CPU) (c : MConf) (hc : Config (GF := GF) c)
    (pc : Addr) (s : State) (code : Switch.Code) (pf : Addr) (t : State)
    (h : run pc s code = some (pf, t) := by rfl) :
    path (GF := GF) cpu c pc (s.own cpu) code pf (t.own cpu) := by
  exact certifyIn BootWindow.covered cpu c hc pc s code pf t h

end M0.Mapped
