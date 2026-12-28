import M0.Boot.Firmware.Overlay
import M0.Certificates.Family.Configure
import M0.Certificates.Family.Nodes

/-! Launch contracts with just the raw tree and the hardware inputs.
Templates are independent of the machine, the launch and the target
payloads. The supported shapes may be extended without changing the
launch conditions or the transfer proof. -/
namespace M0.Runtime
open MachCSL Iris Reloc Family

def SupportedDTB (templates : List File) (dt : File) : Prop :=
  (templates.any fun src => Raw.compatible src dt) = true

def LaunchConditions (m : MachineConfig) (img : Image) (dt : File) (pa : PAddr)
    (fw hid : Nat) : Prop :=
  ∃ s : Selection m dt pa fw hid,
    img.fits s.input.config = true ∧ Reset.pc.toNat + Reset.size ≤ s.input.config.kernelFloor ∧
    Geometry.Suitable s.input.config

def ResetConditions (m : MachineConfig) (img : Image) (dt : File) (fw : Nat)
    (a : Reset.Args) : Prop :=
  ∃ s : Selection m dt a.blob fw a.hid.toNat, s.input.Stub s.index a ∧
    img.fits s.input.config = true ∧ Geometry.Suitable s.input.config

variable {m : MachineConfig} {img : Image} {dt : File} {pa : PAddr} {fw hid : Nat}
    {a : Reset.Args} {templates : List File}

instance : Decidable (SupportedDTB templates dt) := by
  unfold SupportedDTB
  infer_instance

theorem LaunchConditions.iff :
    LaunchConditions m img dt pa fw hid ↔ deviceFits m img dt pa fw hid (FromFile.harts dt) = true := by
  rw [deviceFits_iff]
  constructor
  · rintro ⟨s,h,k,g⟩
    exact ⟨s,h,k,g,(FromFile.harts_eq s.input.decoded).symm⟩
  · rintro ⟨s,h,k,g,_⟩
    exact ⟨s,h,k,g⟩

theorem ResetConditions.iff :
    ResetConditions m img dt fw a ↔ stubFits m img dt fw a (FromFile.harts dt) = true := by
  rw [stubFits_iff]
  constructor
  · rintro ⟨s,h,k,g⟩
    exact ⟨s,h,k,g,(FromFile.harts_eq s.input.decoded).symm⟩
  · rintro ⟨s,h,k,g,_⟩
    exact ⟨s,h,k,g⟩

/-- For a well-typed reset program, the two firmware byte checks are
theorems. Its physical address and hart arguments still have to match. -/
theorem ResetConditions.launch_iff :
    ResetConditions m img dt fw a ↔ LaunchConditions m img dt a.blob fw a.hid.toNat := by
  rw [ResetConditions.iff,LaunchConditions.iff,stubFits,a.programFits,a.handlerFits]
  simp

instance : Decidable (LaunchConditions m img dt pa fw hid) :=
  decidable_of_iff _ LaunchConditions.iff.symm

instance : Decidable (ResetConditions m img dt fw a) :=
  decidable_of_iff _ ResetConditions.launch_iff.symm

/-- Each element is proved once. No element is selected by consulting a trace. -/
def VerifiedLayouts (img : Image) (templates : List File) : Prop :=
  ∀ src ∈ templates, Uniform img src

theorem VerifiedLayouts.cons {src : File} (h : Uniform img src)
    (tail : VerifiedLayouts img templates) :
    VerifiedLayouts img (src :: templates) := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl|later
  · exact h
  · exact tail x later

theorem VerifiedLayouts.nil : VerifiedLayouts img [] := fun _ h => nomatch h

theorem VerifiedLayouts.single {src : File} (u : Uniform img src) :
    VerifiedLayouts img [src] :=
  VerifiedLayouts.cons u VerifiedLayouts.nil

theorem VerifiedLayouts.configured {src : File}
    (proof : VerifiedLayouts img templates) (mem : src ∈ templates) (editable : Editable src)
    (ram : RamBank) (settings : List (Setting src)) (enabled : Nat → Bool) :
    SupportedDTB templates (configure src ram settings enabled) :=
  List.any_eq_true.mpr ⟨src,mem,(proof src mem).configured editable ram settings enabled⟩

theorem VerifiedLayouts.certificate (layouts : VerifiedLayouts img templates)
    (supported : SupportedDTB templates dt) (s : Selection m dt pa fw hid) :
    Nonempty (Reloc.Certificate img dt s.input.config.harts) := by
  obtain ⟨src,mem,ok⟩ := List.any_eq_true.mp supported
  exact (layouts src mem).instantiate ok _ s.input.decoded (Nat.zero_lt_of_lt s.index.isLt)

variable [Board] [Reset.StubWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx]

theorem VerifiedLayouts.supervisor (layouts : VerifiedLayouts img templates)
    (linked : Linked img) (supported : SupportedDTB templates dt)
    (fits : LaunchConditions machine img dt pa fw hid) :
    SupervisorSafety (GF := GF) img dt pa fw hid := by
  obtain ⟨s,image,reserved,geometry⟩ := fits
  obtain ⟨c⟩ := layouts.certificate supported s
  exact ⟨s,s.input.supervisorCertified s.index c linked image reserved geometry⟩

theorem VerifiedLayouts.reset (layouts : VerifiedLayouts img templates)
    (linked : Linked img) (supported : SupportedDTB templates dt)
    (fits : ResetConditions machine img dt fw a) :
    ResetSafety (GF := GF) img dt fw a := by
  obtain ⟨s,args,image,geometry⟩ := fits
  obtain ⟨c⟩ := layouts.certificate supported s
  exact ⟨s,s.input.bootCertified s.index c a args linked image geometry⟩

end M0.Runtime
