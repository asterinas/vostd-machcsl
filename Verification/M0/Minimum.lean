import Verification.M0.LowSpace

/-! Exact bank size for the linked image. For high memory the
computed low window must also fit the AP and descriptor budgets.
Ordinary boot files satisfy this by the decoder's count bound. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Runtime.Geometry DtbPlacement
open M0.Artifact (image)

set_option maxHeartbeats 1300000
set_option maxRecDepth 65536

/-- No address, execution state, AP count or trace is an input to this
predicate. The count and the size of the file come from the decoder. -/
def Feasible (m : MachineConfig) (dt : File) (r : Resources) (fw hid : Nat) : Prop :=
  r.Covered m ∧ r.ram.base % 4096 = 0 ∧ r.ram.size % 4096 = 0 ∧
  r.ram.base < imageStart ∧ Reset.pc.toNat + Reset.size ≤ r.ram.base + fw ∧
  r.ram.base + fw ≤ imageStart ∧ r.ids.Nodup ∧ hid ∈ r.ids ∧
  leastBytes r.ram.base r.ids.length dt.size ≤ r.ram.size

/-- In small banks reserve exactly the rounded file and one page.
For high RAM expand the standard low window to fit the actual DTB. -/
def placement (ram : RamBank) (bytes : Nat) : PAddr :=
  lowWindow ram (if ram.limit ≤ 2^32 then fileGap bytes else highGap bytes)

variable {m : MachineConfig} {dt : File} {r : Resources} {fw hid : Nat} {pa : PAddr}

instance : Decidable (Feasible m dt r fw hid) := by
  unfold Feasible
  infer_instance

private theorem floor_le {img : Image} {b : BootConfig}
    (elf : img.fits b = true) (existsStart : img.segments.any (fun s => s.pa == imageStart) = true) :
    b.kernelFloor ≤ imageStart := by
  obtain ⟨s,mem,atStart⟩ := List.any_eq_true.mp existsStart
  have floor := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp elf s mem)).1
  rw [beq_iff_eq] at atStart
  exact Nat.le_trans floor (Nat.le_of_eq atStart)

variable [platform : Board]

theorem Feasible.necessary (read : Runtime.discover dt = some r)
    (space : SizeBoundApplies r dt.size) (ok : LaunchConditions machine image dt pa fw hid) :
    Feasible machine dt r fw hid := by
  have fit := (Resources.launch_iff read rfl).mp ok
  have cov := fit.covered
  obtain ⟨_,distinct,_,sup,on,elf,stub,geo⟩ := fit
  have floor := floor_le elf (by kernel_rfl)
  refine ⟨cov,sup.valid.basePage,sup.valid.sizePage,geo.before,stub,
    floor,distinct,on,?_⟩
  by_cases low : r.ram.limit ≤ 2^32
  · have h := least_necessary (b := r.config dt pa fw) sup.valid geo low
    exact h
  · have start := Nat.le_trans platform.compatible.aboveDevices cov.2.1
    have le := (space.resolve_left low).least start sup.valid.basePage geo.before
    have enough : 2^32 - r.ram.base ≤ r.ram.size := by
      unfold RamBank.limit at low
      omega
    exact Nat.le_trans le enough

private theorem Feasible.small (ok : Feasible machine dt r fw hid)
    (read : Runtime.discover dt = some r) (low : r.ram.limit ≤ 2^32) :
    r.Fits machine image dt (placement r.ram dt.size) fw hid := by
  obtain ⟨host,base,size,before,reset,fwTop,distinct,on,enough⟩ := ok
  let gap := fileGap dt.size
  let addr := placement r.ram dt.size
  let b := r.config dt addr fw
  have here : addr.toNat = r.ram.limit - gap := by
    simp only [addr,placement,ite_eq_left low,lowWindow,windowAt,Nat.min_eq_left low,
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega : r.ram.limit - gap < 2^64)
  have first := least_start (bytes := dt.size) (n := r.ids.length) before
  have endp : imageStart < imageEnd := by decide +kernel
  have room : imageEnd + gap < r.ram.limit := by
    unfold RamBank.limit gap
    omega
  obtain ⟨align,blob,_⟩ := gap_spec dt.size
  have reserve : b.dtbReserve = gap := by
    change r.ram.limit - addr.toNat = gap
    omega
  have valid : b.Valid := by
    refine ⟨List.length_pos_of_mem on,base,size,Nat.lt_of_le_of_lt low (by decide),
      ?_,by rw [reserve]; exact align,?_,?_⟩
    · rw [reserve]
      change fw + gap < r.ram.size
      unfold RamBank.limit at room
      omega
    · exact Nat.le_trans (Nat.le_add_right ..) (discover_bytes read)
    · rw [reserve]
      exact Nat.le_of_add_right_le blob
  have geo := least_sufficient valid low before reserve enough
  have present := Resources.namespace_iff.mp host.1
  have pos : 0 < gap := Nat.lt_of_lt_of_le (by omega : 0 < dt.size + 4096) blob
  refine ⟨show addr.toNat < r.ram.limit by omega,distinct,present,
    ⟨valid,Resources.count_le distinct present,host.2⟩,on,?_,reset,geo⟩
  have segments : ∀ s ∈ image.segments, imageStart ≤ s.pa ∧ s.pa + s.memsz ≤ imageEnd :=
    by decide +kernel
  change image.fits b = true
  refine List.all_eq_true.mpr fun s mem => Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (Nat.le_trans fwTop (segments s mem).1),decide_eq_true ?_⟩
  rw [valid.dtb_toNat]
  apply Nat.le_trans (segments s mem).2
  rw [BootConfig.dtbStart,reserve]
  change imageEnd ≤ r.ram.limit - gap
  omega

theorem Feasible.launch (ok : Feasible machine dt r fw hid) (read : Runtime.discover dt = some r)
    (space : SizeBoundApplies r dt.size) :
    LaunchConditions machine image dt (placement r.ram dt.size) fw hid := by
  apply (Resources.launch_iff read rfl).mpr
  by_cases low : r.ram.limit ≤ 2^32
  · exact ok.small read low
  obtain ⟨host,base,size,before,reset,fwTop,distinct,on,_⟩ := ok
  have start := Nat.le_trans platform.compatible.aboveDevices host.2.1
  have budget := (space.resolve_left low).range (List.length_pos_of_mem on)
    start base before reset fwTop
  have enough : 2^32 - r.ram.base ≤ r.ram.size := by
    unfold RamBank.limit at low
    omega
  obtain ⟨page,blob⟩ := highGap_spec dt.size
  have loc := (budget.lowAddress (ram := r.ram) enough size page blob).1
  rw [placement,ite_eq_right low]
  exact Resources.Fits.of_range budget enough size host.2
    (Nat.le_trans (Nat.le_add_right ..) (discover_bytes read)) loc
    (Nat.le_refl _) distinct (Resources.namespace_iff.mp host.1) on

theorem feasible_iff (read : Runtime.discover dt = some r)
    (space : SizeBoundApplies r dt.size) :
    Feasible machine dt r fw hid ↔ ∃ pa, LaunchConditions machine image dt pa fw hid :=
  ⟨fun fit => ⟨_,fit.launch read space⟩,fun ⟨_,ok⟩ => Feasible.necessary read space ok⟩

omit platform in
theorem placement_lt (ram : RamBank) (bytes : Nat) : (placement ram bytes).toNat < 2^32 := by
  have pos := (gap_spec bytes).2.1
  have wide := (highGap_spec bytes).2
  unfold placement lowWindow windowAt
  rw [BitVec.toNat_ofNat]
  split <;> omega

theorem Feasible.firmware (ok : Feasible machine dt r fw hid) (read : Runtime.discover dt = some r)
    (space : SizeBoundApplies r dt.size) (small : hid < 2^11) :
    let pa := placement r.ram dt.size
    ResetConditions machine image dt fw (Reset.forBoot hid pa) ∧
      (Reset.forBoot hid pa).hid.toNat = hid ∧ (Reset.forBoot hid pa).blob = pa :=
  encode (ok.launch read space) small (placement_lt _ _)

theorem feasible_reset_iff (read : Runtime.discover dt = some r)
    (space : SizeBoundApplies r dt.size) :
    (Feasible machine dt r fw hid ∧ hid < 2^11) ↔
      ∃ a : Reset.Args, ResetConditions machine image dt fw a ∧ a.hid.toNat = hid := by
  constructor
  · rintro ⟨ok,small⟩
    have out := ok.firmware read space small
    exact ⟨_,out.1,out.2.1⟩
  rintro ⟨a,fit,rfl⟩
  exact ⟨Feasible.necessary read space (ResetConditions.launch_iff.mp fit),reset_bound read fit⟩

variable [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx]

theorem BootFile.at_minimum (file : BootFile dt) (read : Runtime.discover dt = some r)
    (space : SizeBoundApplies r dt.size) (ok : Feasible machine dt r fw hid) :
    SupervisorSafety (GF := GF) image dt (placement r.ram dt.size) fw hid :=
  file.supervisor (ok.launch read space)

theorem BootFile.reset_at_minimum (file : BootFile dt) (read : Runtime.discover dt = some r)
    (space : SizeBoundApplies r dt.size) (ok : Feasible machine dt r fw hid) (small : hid < 2^11) :
    ResetSafety (GF := GF) image dt fw (Reset.forBoot hid (placement r.ram dt.size)) :=
  file.reset (ok.firmware read space small).1

end M0.FileChecks
