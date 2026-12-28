import M0.Safety.Universal
import M0.Certificates.Family.PayloadResources

/-! Reuse both boot proofs on a complete family of devices with
identical boot resources. Apply an arbitrary number of edits without
rerunning the status checks or reselecting the boot hart. -/
namespace M0.Runtime
open MachCSL Iris Reloc Family

variable {m : MachineConfig} {img : Image} {dt target src : File} {pa : PAddr}
    {fw hid : Nat} {a : Reset.Args} {templates : List File}

private def Selection.transfer (s : Selection m dt pa fw hid)
    (size : target.size = dt.size) (eq : discover target = discover dt) :
    Selection m target pa fw hid :=
  ⟨⟨s.input.resources,eq.trans s.input.decoded,s.input.placement,s.input.distinct,
    s.input.present,by simpa only [Resources.config,size] using s.input.supported⟩,
    s.index,s.selected⟩

private theorem Selection.transfer_config (s : Selection m dt pa fw hid)
    (size : target.size = dt.size) (eq : discover target = discover dt) :
    (s.transfer size eq).input.config = s.input.config := by
  simp only [Selection.transfer,Input.config,Resources.config,size]

theorem LaunchConditions.transfer (ok : LaunchConditions m img dt pa fw hid)
    (size : target.size = dt.size) (eq : discover target = discover dt) :
    LaunchConditions m img target pa fw hid := by
  obtain ⟨s,fit⟩ := ok
  refine ⟨s.transfer size eq,?_⟩
  rwa [s.transfer_config size eq]

theorem ResetConditions.transfer (ok : ResetConditions m img dt fw a)
    (size : target.size = dt.size) (eq : discover target = discover dt) :
    ResetConditions m img target fw a := by
  obtain ⟨s,stub,fit⟩ := ok
  refine ⟨s.transfer size eq,⟨stub.id,stub.address,?_,stub.program,stub.handler⟩,?_⟩
  · rw [s.transfer_config size eq]
    exact stub.reserved
  rwa [s.transfer_config size eq]

theorem VerifiedLayouts.patched (proof : VerifiedLayouts img templates)
    (mem : src ∈ templates) (ok : Raw.compatible src dt = true)
    (xs : List (Payloads.Update src)) : SupportedDTB templates (Payloads.patch dt xs) :=
  List.any_eq_true.mpr ⟨src,mem,(proof src mem).patched ok xs⟩

variable [Board] [Reset.StubWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx]

theorem VerifiedLayouts.supervisor_patched (proof : VerifiedLayouts img templates)
    (linked : Linked img) (mem : src ∈ templates) (ok : Raw.compatible src dt = true)
    (safe : Payloads.protects src = true) (fits : LaunchConditions machine img dt pa fw hid)
    (xs : List (Payloads.Update src)) :
    SupervisorSafety (GF := GF) img (Payloads.patch dt xs) pa fw hid :=
  proof.supervisor linked (proof.patched mem ok xs)
    (fits.transfer (Payloads.size dt xs) (Payloads.resources (proof src mem) ok safe xs))

theorem VerifiedLayouts.reset_patched (proof : VerifiedLayouts img templates)
    (linked : Linked img) (mem : src ∈ templates) (ok : Raw.compatible src dt = true)
    (safe : Payloads.protects src = true) (fits : ResetConditions machine img dt fw a)
    (xs : List (Payloads.Update src)) :
    ResetSafety (GF := GF) img (Payloads.patch dt xs) fw a :=
  proof.reset linked (proof.patched mem ok xs)
    (fits.transfer (Payloads.size dt xs) (Payloads.resources (proof src mem) ok safe xs))

end M0.Runtime
