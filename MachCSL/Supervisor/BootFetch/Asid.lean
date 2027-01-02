import MachCSL.WpSmodeSfence

/-! An SFENCE.VMA with a nonzero second register selects an ASID,
even when that register contains zero. Global entries and other
translation stages survive this fence. -/
namespace MachCSL.BootFetch
open Iris Iris.ProgramLogic Iris.BI Iris.ProofMode Std
open Sail LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000


def clear (asid : BitVec 16) (orig : Tlb) (n : Nat) : Tlb :=
  Vector.ofFn fun i : Fin 64 =>
    if i.val < n then
      match orig[i] with
      | none => none
      | some e => if flush_TLB_Entry e (some asid) none none .S_Stage then none else some e
    else orig[i]

theorem clear_def (asid : BitVec 16) (orig : Tlb) (n : Nat) : clear asid orig n =
  Vector.ofFn fun i : Fin 64 =>
    if i.val < n then
      match orig[i] with
      | none => none
      | some e => if flush_TLB_Entry e (some asid) none none .S_Stage then none else some e
    else orig[i] := rfl

theorem clear_sub (asid : BitVec 16) (orig : Tlb) (n : Nat) (i : Fin 64) (e : TLB_Entry)
    (kept : (clear asid orig n)[i.val] = some e) : orig[i.val] = some e := by
  simp only [clear,Vector.getElem_ofFn] at kept
  split at kept
  · cases eq : orig[i.val] with
    | none => simp [eq] at kept
    | some x =>
      simp_all
  exact kept

theorem clear_zero (asid : BitVec 16) (orig : Tlb) : clear asid orig 0 = orig := by
  ext i j
  simp [clear]

theorem clear_at (asid : BitVec 16) (orig : Tlb) (i : Int) (hi : i.toNat < 64) :
    (clear asid orig i.toNat)[i]! = orig[i.toNat]'hi := by
  show ((clear asid orig i.toNat)[i.toNat]! : Option TLB_Entry) = _
  rw [getElem!_pos (clear asid orig i.toNat) i.toNat hi]
  simp only [clear,Vector.getElem_ofFn,ite_eq_right (Nat.lt_irrefl _)]
  rfl

theorem clear_step (asid : BitVec 16) (orig : Tlb) (i : Nat) (hi : i < 64) :
    clear asid orig (i+1) =
      match orig[i] with
      | none => clear asid orig i
      | some e => if flush_TLB_Entry e (some asid) none none .S_Stage then
          vectorUpdate (clear asid orig i) i none else clear asid orig i := by
  apply Vector.ext
  intro j hj
  by_cases same : i = j
  · subst j
    cases eq : orig[i] with
    | none => simp [clear,eq]
    | some x =>
      cases del : flush_TLB_Entry x (some asid) none none .S_Stage <;>
        simp [clear,eq,del,vectorUpdate,Vector.getElem_set! hi]
  have iff : j < i+1 ↔ j < i := by omega
  cases eq : orig[i] with
  | none => simp [clear,iff]
  | some x =>
    cases del : flush_TLB_Entry x (some asid) none none .S_Stage <;>
      simp [clear,iff,del,vectorUpdate,Vector.getElem_set! hj,same]

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF]

theorem flushAsid (cpu : CPU) (asid : BitVec 16) (orig : Tlb) (Φ : Unit → IProp GF) :
    Register.tlb ↦ᵣ[cpu] orig ∗ ▷ (Register.tlb ↦ᵣ[cpu] (clear asid orig 64) -∗ Φ ())
    ⊢ swp cpu (flush_TLB (some asid) none none .S_Stage) Φ := by
  iintro ⟨Htlb,HΦ⟩
  unfold flush_TLB
  swp_run 4
  simp only [IntRange.instForIn'IntInferInstanceMembershipOfMonad, IntRange.forIn'_eq]
  iapply swp_bind
  iapply swp_intrange_loop_inv cpu _ rfl _
    (fun i => iprop(Register.tlb ↦ᵣ[cpu] clear asid orig i.toNat)) _ _ (by decide) (by decide) _
  simp only [Int.toNat_zero,clear_zero,
    show ((({ stop := (63 : Int), step_pos := by omega } : IntRange)).stop + 1).toNat = 64 from rfl]
  iframe
  isplitl []
  · imodintro
    iintro %j %hj %Ψ ⟨Htlb,HΨ⟩
    rw [mem_intrange_iff _ rfl] at hj
    have bounds : (0 : Int) ≤ j ∧ j ≤ 63 := hj
    have hi : j.toNat < 64 := by omega
    have succ : (j+1).toNat = j.toNat + 1 := by omega
    swp_run 4
    simp only [← clear_def]
    rw [clear_at asid orig j hi,clear_step asid orig _ hi]
    cases eq : orig[j.toNat] with
    | none =>
      swp_run 6
      iapply HΨ $$ Htlb
    | some e =>
      cases selected : flush_TLB_Entry e (some asid) none none .S_Stage <;>
        swp_run 12 <;> iapply HΨ $$ Htlb
  iintro Htlb
  swp_run 4
  iapply HΦ $$ Htlb

theorem fenceAsid (cpu : CPU) (cfg : MConf) (sie : Bool) (ok : SConfPhys (GF := GF) cfg sie)
    (pc npc : BitVec 64) (r : RegMap) (rs : BitVec 5) (nz : rs ≠ 0#5) (orig : Tlb) :
    execSpecPP (GF := GF) cpu (.own 1) .Supervisor cfg .Supervisor cfg
      (.SFENCE_VMA (.Regidx 0#5,.Regidx rs)) pc npc npc
      iprop(gprFile cpu r ∗ Register.tlb ↦ᵣ[cpu] orig)
      iprop(gprFile cpu r ∗ Register.tlb ↦ᵣ[cpu] (clear (BitVec.extractLsb' 0 16 (r.get rs)) orig 64)) := by
  intro Φ
  iintro ⟨HmConf,HPC,HnextPC,⟨HF,Htlb⟩,HΦ⟩
  conf_cases HmConf
  obtain ⟨hpmp,hms,hpmm,hlpe⟩ := ok
  obtain ⟨hSIE,hMPRV,hSXL,hMXR,hTSR,hTVM,hFS,hXS,hVS,hSD,hMPP⟩ := hms
  unfold execute execute_SFENCE_VMA
  have other : (regidx.Regidx rs != zreg) = true := by
    change (!(rs == 0#5)) = true
    simp [nz]
  generalize hW : flush_TLB = W
  swp_run 20
  iapply swp_bind
  iapply swp_rX_file
  iframe HF
  iintro HF
  swp_run 40
  have legal : BitVec.extractLsb' 20 1 cfg.1 ≠ 1#1 := by
    exact hTVM ▸ (by decide : 0#1 ≠ 1#1)
  try erw [dite_eq_right legal]
  have align : BitVec.setWidth 16 (BitVec.extractLsb' 0 ((Functions.asidlen - 1 : Int).toNat + 1) (r.get rs)) =
      BitVec.extractLsb' 0 16 (r.get rs) := BitVec.setWidth_eq _
  rw [align]
  subst hW
  iapply swp_bind
  iapply flushAsid cpu (BitVec.extractLsb' 0 16 (r.get rs)) orig
  iframe Htlb
  inext
  iintro Htlb
  swp_run 4
  conf_intro HmConf
  iapply HΦ $$ HmConf HPC HnextPC [HF Htlb]
  iframe HF Htlb

end MachCSL.BootFetch
