import M0.Safety.Handoff

/-! Factor physical hardware out of the launch check. The required
hart namespace includes gaps up to the highest enabled ID. The RAM
requirement is exactly the advertised bank. The resulting pair is a
resource requirement, not a claim that a particular board exists. -/
namespace M0.Runtime
open MachCSL DtbPlacement

set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

namespace Resources

def namespaceSize : List Nat → Nat
  | [] => 0
  | id::ids => max (id + 1) (namespaceSize ids)

theorem namespace_iff {ids : List Nat} {n : Nat} :
    namespaceSize ids ≤ n ↔ ∀ id ∈ ids, id < n := by
  induction ids with
  | nil => simp [namespaceSize]
  | cons x xs ih => simp [namespaceSize,Nat.max_le,ih,Nat.succ_le_iff]

def required (r : Resources) : MachineConfig := ⟨namespaceSize r.ids,r.ram⟩

def Covered (r : Resources) (m : MachineConfig) : Prop :=
  r.required.harts ≤ m.harts ∧ r.ram.Within m.ram

instance (r : Resources) (m : MachineConfig) : Decidable (r.Covered m) := by
  unfold Covered RamBank.Within
  infer_instance

variable {r : Resources} {m n : MachineConfig} {img : Image} {dt : File}
    {pa : PAddr} {fw hid : Nat} {a : Reset.Args}

theorem covered_self (r : Resources) : r.Covered r.required :=
  ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

theorem Fits.covered (fit : r.Fits m img dt pa fw hid) : r.Covered m :=
  ⟨namespace_iff.mpr fit.2.2.1,fit.2.2.2.1.bank⟩

theorem Fits.on_machine (fit : r.Fits m img dt pa fw hid) (host : r.Covered n) :
    r.Fits n img dt pa fw hid := by
  obtain ⟨place,distinct,_,supported,rest⟩ := fit
  have present := namespace_iff.mp host.1
  exact ⟨place,distinct,present,⟨supported.valid,Resources.count_le distinct present,host.2⟩,rest⟩

theorem launch_on (read : discover dt = some r) :
    LaunchConditions m img dt pa fw hid ↔
      r.Covered m ∧ LaunchConditions r.required img dt pa fw hid := by
  rw [launch_iff read rfl,launch_iff read rfl]
  exact ⟨fun ok => ⟨ok.covered,ok.on_machine r.covered_self⟩,fun h => h.2.on_machine h.1⟩

theorem reset_on (read : discover dt = some r) :
    ResetConditions m img dt fw a ↔ r.Covered m ∧ ResetConditions r.required img dt fw a := by
  rw [ResetConditions.launch_iff,ResetConditions.launch_iff,launch_on read]

end Resources

namespace DtbPlacement

variable {r : Resources} {m : MachineConfig} {img : Image} {dt : File}
    {fw : Nat} {wanted : Option Nat} {s : Handoff} {a : Reset.Args} {reset : Bool}

theorem choose_on :
    choose m img dt r fw wanted reset = some s ↔
      r.Covered m ∧ choose r.required img dt r fw wanted reset = some s := by
  unfold choose
  cases pick : r.ids.find? (allowed wanted reset) with
  | none => simp
  | some id =>
    by_cases fits : r.Fits m img dt (first img dt r fw) fw id
    · have other := fits.on_machine r.covered_self
      simp only [bind,Option.bind,guard,ite_eq_left fits,ite_eq_left other,true_and,fits.covered]
    by_cases ok : r.Covered m
    · have failed : ¬ r.Fits r.required img dt (first img dt r fw) fw id :=
        fun x => fits (x.on_machine ok)
      simp only [bind,Option.bind,guard,ite_eq_right fits,ite_eq_right failed,true_and,ok]
    simp only [bind,Option.bind,guard,ite_eq_right fits,ok,false_and]
    split <;> exact iff_of_false (by intro impossible; cases impossible) (fun h => h)

theorem handoff_on (read : discover dt = some r) :
    handoff m img dt fw wanted = some s ↔
      r.Covered m ∧ handoff r.required img dt fw wanted = some s := by
  simp only [handoff,read,Option.bind_some]
  exact choose_on

theorem firmware_on (read : discover dt = some r) :
    firmware m img dt fw wanted = some a ↔
      r.Covered m ∧ firmware r.required img dt fw wanted = some a := by
  simp only [firmware,read,Option.bind_some,Option.map_eq_some_iff]
  constructor
  · rintro ⟨s,h,rfl⟩
    obtain ⟨ok,h⟩ := choose_on.mp h
    exact ⟨ok,s,h,rfl⟩
  · rintro ⟨ok,s,h,rfl⟩
    exact ⟨s,choose_on.mpr ⟨ok,h⟩,rfl⟩

end DtbPlacement
end M0.Runtime
