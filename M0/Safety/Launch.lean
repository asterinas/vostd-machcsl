import M0.Safety.Budget

/-! Launch an already certified ELF and DTB on another board. These
checks only decode inputs and compare layout bounds. No dispatcher,
budget or intermediate machine state occurs in the checks. -/

namespace M0.Runtime
open MachCSL LeanRV64D Reloc Metadata Iris

set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def deviceFits (m : MachineConfig) (img : Image) (dt : File) (pa : PAddr)
    (fw hid harts : Nat) : Bool :=
  match selectHart m dt pa fw hid with
  | none => false
  | some s =>
    let b := s.input.config
    img.fits b && decide (Reset.pc.toNat + Reset.size ≤ b.kernelFloor ∧
      Geometry.Suitable b ∧ b.harts = harts)

def stubFits (m : MachineConfig) (img : Image) (dt : File) (fw : Nat)
    (a : Reset.Args) (harts : Nat) : Bool :=
  a.fits Reset.pc a.program && a.fits Reset.vector Sbi.fallbackWords &&
    deviceFits m img dt a.blob fw a.hid.toNat harts

variable {dt : File} {pa : PAddr} {fw hid harts : Nat} {img : Image} {m : MachineConfig}
    {a : Reset.Args}

theorem deviceFits_iff :
    deviceFits m img dt pa fw hid harts = true ↔
      ∃ s : Selection m dt pa fw hid,
        img.fits s.input.config = true ∧ Reset.pc.toNat + Reset.size ≤ s.input.config.kernelFloor ∧
        Geometry.Suitable s.input.config ∧ s.input.config.harts = harts := by
  constructor
  · unfold deviceFits
    split
    · intro; contradiction
    intro h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨_,h⟩
  rintro ⟨⟨i,k,rfl⟩,fits,h⟩
  rw [deviceFits,i.select]
  exact Bool.and_eq_true_iff.mpr ⟨fits,decide_eq_true h⟩

theorem stubFits_iff :
    stubFits m img dt fw a harts = true ↔
      ∃ s : Selection m dt a.blob fw a.hid.toNat, s.input.Stub s.index a ∧
        img.fits s.input.config = true ∧ Geometry.Suitable s.input.config ∧
        s.input.config.harts = harts := by
  rw [stubFits,Bool.and_eq_true,Bool.and_eq_true,deviceFits_iff]
  constructor
  · rintro ⟨⟨prog,handler⟩,s,fits,reserved,h⟩
    have id : a.hid = bootHid (s.input.hart s.index) := by
      rw [bootHid,s.selected]; simp
    exact ⟨s,⟨id,rfl,reserved,prog,handler⟩,fits,h⟩
  rintro ⟨s,args,fits,h⟩
  exact ⟨⟨args.program,args.handler⟩,s,fits,args.reserved,h⟩

variable [platform : Board] (c : Certificate img dt harts)

include c in
theorem checkDeviceCertified (linked : Linked img)
    (fits : deviceFits machine img dt pa fw hid harts = true) :
    ∃ n count, ∀ budget, checkDevice img dt pa fw hid budget =
      if n ≤ budget then some (n,count) else none := by
  obtain ⟨⟨i,k,rfl⟩,image,reserved,h,rfl⟩ := deviceFits_iff.mp fits
  have mapped := i.mappedOfSuitable h
  obtain ⟨n,count,_,proof⟩ := i.certifiedBudget c h
    (i.geometryFits h linked.tailLayout image)
  have bound := Nat.le_trans (Nat.add_le_add_left i.supported.valid.header _) mapped
  refine ⟨n,count,fun budget => ?_⟩
  rw [i.checkDevice_eq k image reserved bound]
  exact proof (other := platform) i k budget

include c in
theorem checkStubCertified (linked : Linked img) (fits : stubFits machine img dt fw a harts = true) :
    ∃ n count, ∀ budget, checkStub img dt fw a budget =
      if n ≤ budget then some (n,count) else none := by
  rw [stubFits,Bool.and_eq_true,Bool.and_eq_true] at fits
  obtain ⟨⟨prog,handler⟩,placement⟩ := fits
  obtain ⟨n,count,eq⟩ := checkDeviceCertified c linked placement
  refine ⟨n,count,fun budget => ?_⟩
  rw [checkStub,ite_eq_left ⟨prog,handler⟩,eq]

variable [Reset.StubWindow] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

/-- A supervisor handoff selects the hart by its hardware ID. -/
abbrev SupervisorSafety (img : Image) (dt : File) (pa : PAddr) (fw hid : Nat) : Prop :=
  ∃ s : Selection machine dt pa fw hid,
    s.input.reachesFormat (GF := GF) s.index img (s.input.supervisorTo s.index img)

/-- Reset uses the encoded DTB pointer and hart ID of the firmware stub. -/
abbrev ResetSafety (img : Image) (dt : File) (fw : Nat) (a : Reset.Args) : Prop :=
  ∃ s : Selection machine dt a.blob fw a.hid.toNat,
    s.input.reachesFormat (GF := GF) s.index img (s.input.bootTo s.index a img)

include c in
theorem fromCertifiedDevice (linked : Linked img)
    (fits : deviceFits machine img dt pa fw hid harts = true) :
    SupervisorSafety (GF := GF) img dt pa fw hid := by
  obtain ⟨s,image,reserved,h,rfl⟩ := deviceFits_iff.mp fits
  exact ⟨s,s.input.supervisorCertified s.index c linked image reserved h⟩

include c in
theorem fromCertifiedStub (linked : Linked img) (fits : stubFits machine img dt fw a harts = true) :
    ResetSafety (GF := GF) img dt fw a := by
  obtain ⟨s,args,image,h,rfl⟩ := stubFits_iff.mp fits
  exact ⟨s,s.input.bootCertified s.index c a args linked image h⟩

end M0.Runtime
