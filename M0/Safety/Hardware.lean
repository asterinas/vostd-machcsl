import M0.Safety.Payloads
import M0.Safety.RamRange
import M0.Certificates.Family.Hardware.Decode

/-! Check placement and hart selection on the hardware parameters.
The launch theorem does not need a decoder or a trace check on each
configured file. Payload updates may be supplied independently. -/
namespace M0.Runtime
open MachCSL Iris Reloc Family

variable {m : MachineConfig} {img : Image} {src dt : File} {pa : PAddr}
    {fw hid : Nat} {a : Reset.Args} {r : Resources}

/-- Only the size of the template occurs in the boot configuration.
All IDs refer to enabled slots and the handoff picks one of those IDs. -/
def Resources.Fits (r : Resources) (m : MachineConfig) (img : Image) (src : File)
    (pa : PAddr) (fw hid : Nat) : Prop :=
  let b := r.config src pa fw
  pa.toNat < r.ram.limit ∧ r.ids.Nodup ∧ (∀ id ∈ r.ids, id < m.harts) ∧
    b.SupportedBy m ∧ hid ∈ r.ids ∧ img.fits b = true ∧
    Reset.pc.toNat + Reset.size ≤ b.kernelFloor ∧ Geometry.Suitable b

instance : Decidable (r.Fits m img src pa fw hid) := by
  unfold Resources.Fits
  infer_instance

theorem Resources.launch_iff (read : discover dt = some r) (size : dt.size = src.size) :
    LaunchConditions m img dt pa fw hid ↔ r.Fits m img src pa fw hid := by
  have cfg : r.config dt pa fw = r.config src pa fw := by rw [config,config,size]
  constructor
  · rintro ⟨⟨⟨q,decoded,place,unique,here,supported⟩,k,selected⟩,image,reserved,geo⟩
    obtain rfl := Option.some.inj (decoded.symm.trans read)
    unfold Fits
    rw [← cfg]
    refine ⟨place,unique,here,supported,?_,image,reserved,geo⟩
    rw [← selected]
    exact List.get_mem _ _
  · intro fit
    unfold Fits at fit
    rw [← cfg] at fit
    obtain ⟨place,unique,here,supported,mem,image,reserved,geo⟩ := fit
    obtain ⟨k,selected⟩ := List.mem_iff_get.mp mem
    exact ⟨⟨⟨r,read,place,unique,here,supported⟩,k,selected⟩,image,reserved,geo⟩

theorem Resources.reset_iff (read : discover dt = some r) (size : dt.size = src.size) :
    ResetConditions m img dt fw a ↔ r.Fits m img src a.blob fw a.hid.toNat :=
  ResetConditions.launch_iff.trans (launch_iff read size)

/-- A capacity check can be reused with different ID lists and with
fewer enabled harts. Only enabled IDs have to be distinct and present. -/
theorem Resources.Fits.of_capacity {k : Nat}
    (space : LaunchCapacity m img src.size r.ram k pa fw)
    (count : r.ids.length ≤ k) (distinct : r.ids.Nodup)
    (present : ∀ id ∈ r.ids, id < m.harts) (active : hid ∈ r.ids) :
    r.Fits m img src pa fw hid := by
  obtain ⟨place,sup,elf,stub,geo⟩ := space.shrink (List.length_pos_of_mem active) count
  exact ⟨place,distinct,present,sup,active,elf,stub,geo⟩

/-- A machine need only contain the enabled IDs. No bound on the
total number of slots is needed to use a memory budget. -/
theorem Resources.count_le (distinct : r.ids.Nodup)
    (present : ∀ id ∈ r.ids, id < m.harts) : r.ids.length ≤ m.harts := by
  have sub : r.ids ⊆ List.range m.harts := fun _ mem => List.mem_range.mpr (present _ mem)
  simpa only [List.length_range] using distinct.length_le_of_subset sub

theorem Resources.Fits.of_range [Board] {minimum n gap : Nat}
    (range : RamRange img r.ram.base minimum n fw gap)
    (enough : minimum ≤ r.ram.size) (size : r.ram.size % 4096 = 0)
    (within : r.ram.Within machine.ram) (header : 40 ≤ src.size)
    (loc : InWindow r.ram src.size gap pa)
    (count : r.ids.length ≤ n) (distinct : r.ids.Nodup)
    (present : ∀ id ∈ r.ids, id < machine.harts) (active : hid ∈ r.ids) :
    r.Fits machine img src pa fw hid := by
  have ok := range.shrink (List.length_pos_of_mem active) count
  have top := Nat.lt_of_le_of_lt within.2 ramLimit_lt
  have space := ok.capacity enough size top within (Resources.count_le distinct present) header loc
  exact of_capacity space (Nat.le_refl _) distinct present active

theorem Resources.Fits.at_start [Board] {minimum n gap : Nat}
    (range : RamRange img r.ram.base minimum n fw gap)
    (enough : minimum ≤ r.ram.size) (size : r.ram.size % 4096 = 0)
    (within : r.ram.Within machine.ram) (header : 40 ≤ src.size)
    (page : gap % 4096 = 0) (fits : src.size + 4096 ≤ gap)
    (count : r.ids.length ≤ n) (distinct : r.ids.Nodup)
    (present : ∀ id ∈ r.ids, id < machine.harts) (active : hid ∈ r.ids) :
    r.Fits machine img src (windowStart r.ram gap) fw hid := by
  have ok := range.shrink (List.length_pos_of_mem active) count
  have top := Nat.lt_of_le_of_lt within.2 ramLimit_lt
  have space := ok.atStart enough size top within (Resources.count_le distinct present) header page fits
  exact of_capacity space (Nat.le_refl _) distinct present active

namespace Reloc.Family.Hardware
variable (hw : Hardware) {n i : Nat}

def ids (n : Nat) := (List.range n).map fun j => (hw.hartId j).toNat

theorem enabled_sublist (n : Nat) : (hw.resources n).ids.Sublist (hw.ids n) :=
  List.filter_sublist.map _

theorem selected (slot : i < n) (enabled : hw.enabled i = true) :
    (hw.hartId i).toNat ∈ (hw.resources n).ids :=
  List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr slot,enabled⟩,rfl⟩

/-- Check the full slot table once and freely vary the enabled mask.
The boot slot is indexed in the original table. -/
theorem fits (space : LaunchCapacity m img src.size hw.ram n pa fw)
    (distinct : (hw.ids n).Nodup) (present : ∀ id ∈ hw.ids n, id < m.harts)
    (slot : i < n) (enabled : hw.enabled i = true) :
    (hw.resources n).Fits m img src pa fw (hw.hartId i).toNat := by
  have sub := hw.enabled_sublist n
  have count : (hw.resources n).ids.length ≤ n := by
    simpa only [ids,List.length_map,List.length_range] using sub.length_le
  exact Resources.Fits.of_capacity space count (sub.nodup distinct)
    (fun id mem => present id (sub.subset mem)) (hw.selected slot enabled)

/-- The image starts below four GiB, so either address width suffices.
The declared size needs a separate bound only for a one-cell field. -/
theorem encodable_of_bounds {w : Fdt.Widths} (low : hw.ram.base < Geometry.imageStart)
    (top : hw.ram.limit < 2^64) (short : w.size = .one → hw.ram.size < 2^32) :
    hw.encodable w := by
  constructor
  · have address : hw.ram.base < 2^32 := Nat.lt_trans low (by decide)
    refine Nat.lt_of_lt_of_le address ?_
    cases w.address <;> decide
  cases h : w.size with
  | one => exact short h
  | two => exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) top

end Reloc.Family.Hardware

namespace Reloc.Family.CpuTable
variable (t : CpuTable src) (hw : Hardware)

/-- For external files, compare the immutable bytes and the status
encodings, then read the RAM tuple and enabled IDs at the table slots.
The equivalence includes both the supported layout and the launch. -/
def acceptsBoot (m : MachineConfig) (img : Image) (dt : File) (pa : PAddr) (fw hid : Nat) :=
  t.accepts dt && decide ((t.extract dt).Fits m img src pa fw hid)

def acceptsReset (m : MachineConfig) (img : Image) (dt : File) (fw : Nat) (a : Reset.Args) :=
  t.acceptsBoot m img dt a.blob fw a.hid.toNat

theorem boot_iff (u : Uniform img src) (ok : t.Valid) :
    t.acceptsBoot m img dt pa fw hid = true ↔
      Raw.compatible src dt = true ∧ LaunchConditions m img dt pa fw hid := by
  rw [acceptsBoot,Bool.and_eq_true,decide_eq_true_eq,t.accepts_iff u ok]
  apply and_congr_right
  intro compat
  have size := (Agreement.check (Bool.and_eq_true_iff.mp compat).1).size
  exact (Resources.launch_iff (t.external u ok ((t.accepts_iff u ok).mpr compat)) size).symm

theorem reset_iff (u : Uniform img src) (ok : t.Valid) :
    t.acceptsReset m img dt fw a = true ↔
      Raw.compatible src dt = true ∧ ResetConditions m img dt fw a := by
  rw [ResetConditions.launch_iff]
  exact t.boot_iff u ok

def patched (xs : List (Payloads.Update src)) := Payloads.patch (t.file hw) xs

theorem decode_patched_iff (u : Uniform img src) (ok : t.Valid) (safe : Payloads.protects src = true)
    (xs : List (Payloads.Update src)) :
    Runtime.discover (t.patched hw xs) = some (hw.resources t.rows.length) ↔
      hw.encodable (Fdt.memoryWidths src) := by
  rw [patched,Payloads.resources u (t.compatible hw u ok) safe xs]
  exact t.decoded_iff hw u ok

theorem decode_patched (u : Uniform img src) (ok : t.Valid) (safe : Payloads.protects src = true)
    (fits : hw.encodable (Fdt.memoryWidths src)) (xs : List (Payloads.Update src)) :
    Runtime.discover (t.patched hw xs) = some (hw.resources t.rows.length) :=
  (t.decode_patched_iff hw u ok safe xs).mpr fits

private theorem encodable (fit : (hw.resources t.rows.length).Fits m img src pa fw hid)
    (short : (Fdt.memoryWidths src).size = .one → hw.ram.size < 2^32) :
    hw.encodable (Fdt.memoryWidths src) :=
  hw.encodable_of_bounds fit.2.2.2.2.2.2.2.before fit.2.2.2.1.valid.top short

variable [Board] [Reset.StubWindow] {hlc : HasLC} {GF : BundledGFunctors}
    [MachGS hlc GF] [CurCtx]

theorem supervisor (linked : Linked img) (u : Uniform img src) (ok : t.Valid)
    (safe : Payloads.protects src = true)
    (short : (Fdt.memoryWidths src).size = .one → hw.ram.size < 2^32)
    (fit : (hw.resources t.rows.length).Fits machine img src pa fw hid)
    (xs : List (Payloads.Update src)) :
    SupervisorSafety (GF := GF) img (t.patched hw xs) pa fw hid := by
  have layouts := VerifiedLayouts.single u
  exact layouts.supervisor_patched linked (.head _) (t.compatible hw u ok) safe
    ((Resources.launch_iff (t.decoded hw u ok (t.encodable hw fit short)) (t.size hw ok)).mpr fit) xs

theorem reset (linked : Linked img) (u : Uniform img src) (ok : t.Valid)
    (safe : Payloads.protects src = true)
    (short : (Fdt.memoryWidths src).size = .one → hw.ram.size < 2^32)
    (fit : (hw.resources t.rows.length).Fits machine img src a.blob fw a.hid.toNat)
    (xs : List (Payloads.Update src)) :
    ResetSafety (GF := GF) img (t.patched hw xs) fw a := by
  have layouts := VerifiedLayouts.single u
  exact layouts.reset_patched linked (.head _) (t.compatible hw u ok) safe
    ((Resources.reset_iff (t.decoded hw u ok (t.encodable hw fit short)) (t.size hw ok)).mpr fit) xs

end Reloc.Family.CpuTable
end M0.Runtime
