import M0.DeviceTree.Capacity
import M0.Boot.Firmware.Encode
import M0.Safety.Hardware

/-! Choose an address and, if requested, synthesize the two variable
firmware instructions. The choice is complete for the original launch
conditions, at a fixed firmware reservation. No DTB template, minimum
RAM size or fixed gap below the end of the bank is required here. -/
namespace M0
open MachCSL

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Reset.Args

/-- The reset AUIPC plus its fixed adjustment ranges over the entire
low 4 GiB, including offsets below the reset PC. -/
theorem blob_lt (a : Args) : a.blob.toNat < 2^32 := by
  let word := a.upper ++ 0#12
  have adjust : 0x80000050#64 + BitVec.signExtend 64 0xfb0#12 = pc := by decide
  change (0x80000050#64 + word.signExtend 64 + BitVec.signExtend 64 0xfb0#12).toNat < _
  rw [BitVec.add_assoc,BitVec.add_comm (word.signExtend 64),← BitVec.add_assoc,adjust,
    BitVec.toNat_add,BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth]
  have pcNat : pc.toNat = 2^31 := by decide
  have bound := word.isLt
  simp only [decide_eq_true_eq]
  split <;> omega

/-- Negative 12-bit immediates sign-extend beyond the one-cell
hart ID namespace used by the parser. -/
theorem hid_lt (a : Args) (fits : a.hid.toNat < 2^32) : a.hid.toNat < 2^11 := by
  rw [hid,BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth] at fits ⊢
  have bound := a.hartImm.isLt
  simp only [decide_eq_true_eq] at fits ⊢
  split at fits <;> split <;> omega

end Reset.Args

namespace Runtime.DtbPlacement

variable {m : MachineConfig} {img : Image} {dt : File} {r : Resources}
    {fw hid : Nat} {pa : PAddr} {a : Reset.Args}

/-- A candidate only. The actual launch check must still succeed. -/
def first (img : Image) (dt : File) (r : Resources) (fw : Nat) : PAddr :=
  BitVec.ofNat 64 (bounds img dt r fw).first

theorem first_le (ok : (bounds img dt r fw).contains pa) :
    (first img dt r fw).toNat = (bounds img dt r fw).first ∧
    (first img dt r fw).toNat ≤ pa.toNat := by
  have lt := pa.isLt
  have bound : (bounds img dt r fw).first ≤ pa.toNat := by
    unfold Range.contains at ok
    split at ok <;> omega
  rw [first,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound lt)]
  exact ⟨rfl,bound⟩

theorem first_mem (ok : (bounds img dt r fw).contains pa) :
    (bounds img dt r fw).contains (first img dt r fw) := by
  obtain ⟨page,_,gap⟩ := bounds_aligned img dt r fw
  have eq := (first_le ok).1
  unfold Range.contains at ok ⊢
  rw [eq]
  split
  · exact ⟨page,Nat.le_refl _,by split at ok <;> omega⟩
  · rename_i a b h
    have edge := gap a b h
    exact ⟨⟨page,Nat.le_refl _,by split at ok <;> omega⟩,Or.inl edge.1⟩

theorem launched (read : discover dt = some r)
    (ok : LaunchConditions m img dt pa fw hid) :
    (bounds img dt r fw).contains pa := by
  obtain ⟨s,elf,_,geo⟩ := ok
  have same := Option.some.inj (read.symm.trans s.input.decoded)
  rw [same]
  exact contains s.input elf geo

/-- A candidate is feasible exactly when *some* address is feasible.
Both disjoint intervals of the allocation test are accounted for. -/
theorem first_iff (read : discover dt = some r) :
    LaunchConditions m img dt (first img dt r fw) fw hid ↔
      ∃ pa, LaunchConditions m img dt pa fw hid := by
  refine ⟨fun ok => ⟨_,ok⟩,?_⟩
  rintro ⟨pa,ok⟩
  have here := first_mem (launched read ok)
  obtain ⟨s,elf,stub,geo⟩ := ok
  have same := Option.some.inj (read.symm.trans s.input.decoded)
  rw [same] at here
  have test := (deviceFits_at s.input s.index elf stub geo.before).mpr here
  rw [s.selected] at test
  rw [same,LaunchConditions.iff,Reloc.Family.FromFile.harts_eq s.input.decoded]
  exact test

theorem reset_bound (read : discover dt = some r) (ok : ResetConditions m img dt fw a) :
    a.hid.toNat < 2^11 := by
  have fit := (Resources.reset_iff read rfl).mp ok
  exact a.hid_lt ((discover_limits read).2.2 _ fit.2.2.2.2.1)

theorem encode (ok : LaunchConditions m img dt pa fw hid)
    (small : hid < 2^11) (low : pa.toNat < 2^32) :
    ResetConditions m img dt fw (Reset.forBoot hid pa) ∧ (Reset.forBoot hid pa).hid.toNat = hid ∧
      (Reset.forBoot hid pa).blob = pa := by
  have after : Reset.pc.toNat ≤ pa.toNat := by
    obtain ⟨s,elf,stub,geo⟩ := ok
    have floor : s.input.config.kernelFloor < s.input.config.dtb.toNat :=
      s.input.supported.valid.reserved.1
    rw [s.input.address] at floor
    omega
  have page : pa.toNat % 4096 = 0 := by
    obtain ⟨s,_⟩ := ok
    exact aligned s.input
  have h := Reset.forBoot_hid pa small
  have p := Reset.forBoot_blob hid after low page
  rw [ResetConditions.launch_iff,h,p]
  exact ⟨ok,rfl,rfl⟩

/-- Completeness for the short stub. A higher address may work for
a supervisor handoff even when no immediate pair works for reset. -/
theorem reset_iff (read : discover dt = some r) :
    (LaunchConditions m img dt (first img dt r fw) fw hid ∧
      hid < 2^11 ∧ (first img dt r fw).toNat < 2^32) ↔
      ∃ a : Reset.Args, ResetConditions m img dt fw a ∧ a.hid.toNat = hid := by
  constructor
  · rintro ⟨ok,h,p⟩
    have out := encode ok h p
    exact ⟨_,out.1,out.2.1⟩
  rintro ⟨a,ok,rfl⟩
  have launch := ResetConditions.launch_iff.mp ok
  have bound := (first_le (launched read launch)).2
  exact ⟨(first_iff read).mpr ⟨_,launch⟩,reset_bound read ok,Nat.lt_of_le_of_lt bound a.blob_lt⟩

end Runtime.DtbPlacement
end M0
