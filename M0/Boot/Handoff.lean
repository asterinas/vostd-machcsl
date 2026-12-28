import M0.Boot.Prefix
import MachCSL.WpSmodePmp

/-! Check the pure premises of the proof at the SBI handoff, using the
same register seed as the concrete Sail run. -/
namespace M0
open MachCSL LeanRV64D

noncomputable def Image.handoff (img : Image) : Option RegFile :=
  match start img 0 with
  | .pure (_, f) => some f
  | _ => none

def handoffRegs (f : RegFile) : RegMap := fun i =>
  if i = 0 then 0 else (hartGprs f)[i.toNat - 1]?.getD 0

theorem handoff_gprs (f : RegFile) : gprList (handoffRegs f) = hartGprs f := by
  rfl

variable [platform : Board]

/-- Check the active hart and all fixed values in `confCells`. -/
def pins (f : RegFile) : Bool :=
  (match f .hart_state with | .HART_ACTIVE () => true | _ => false) &&
  f .misa == resetMisa && f .mseccfg == 0#64 && f .pma_regions == bootPMA &&
  (f .htif_tohost_base).isNone && f .elp == 0#1 && f .senvcfg == 0#64 &&
  f .mstateen0 == 0#64 && f .sstateen0 == 0#32 && f .hstatus == 0x200000000#64 &&
  f .triggers == Vector.replicate 8 (.T_disabled default) && (f .written_trigger_index).isNone

def HandoffAt (f : RegFile) (hartId blob : BitVec 64) : Prop :=
  f .PC = Bare.entryPC ∧ (f .cur_privilege == .Supervisor) = true ∧
  f .nextPC = f .PC ∧ pins f = true ∧
  f .x10 = hartId ∧ f .x11 = blob ∧ f .satp = 0#64 ∧
  (∀ i : Fin 64, ((f .tlb)[i.val]).isNone = true) ∧
  f .menvcfg = menvcfgS ∧ f .mie &&& ~~~f .mideleg = 0#64 ∧
  smFacts (f .mstatus) false ∧ pmpEnt0Ok (f .pmpcfg_n) (f .pmpaddr_n)

abbrev HandoffReady (f : RegFile) : Prop := HandoffAt f 0 dtb

instance (f : RegFile) : Decidable (HandoffReady f) := by
  unfold HandoffReady HandoffAt smFacts pmpEnt0Ok
  infer_instance

noncomputable def Image.handoffOK (img : Image) : Bool :=
  match img.handoff with
  | none => false
  | some f => decide (HandoffReady f)

theorem Image.handoff_ready (img : Image) (h : img.handoffOK = true) :
    ∃ f, img.handoff = some f ∧ HandoffReady f := by
  unfold Image.handoffOK at h
  cases he : img.handoff with
  | some f =>
    rw [he] at h
    exact ⟨f, rfl, of_decide_eq_true h⟩
  | none => rw [he] at h; contradiction

theorem HandoffAt.bare [TorRam] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF]
    {f : RegFile} {hartId blob : BitVec 64} (h : HandoffAt f hartId blob) :
    SConfBare (GF := GF) (MConf.ofRegs f) false := by
  obtain ⟨_, _, _, _, _, _, hs, _, he, _, hsm, hpmp⟩ := h
  refine ⟨⟨fun i q => pmpPassesS_ent0 i q _ hpmp, hsm, ?_, ?_⟩, ?_⟩
  all_goals simp only [MConf.ofRegs, hs, he]; rfl

end M0
