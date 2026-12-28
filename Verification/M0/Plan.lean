import Verification.M0.Banks
import Verification.M0.Search.Split

/-! Compute a pair of concrete choices for the loaded DTB. The result
is checked by kernel reduction. In particular, the tool can distinguish
a successful parser proof from the existence of a launch. -/
namespace M0.FileChecks
open Lean MachCSL M0.Runtime DtbPlacement
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

structure Proposal where
  resources : Resources
  fw : Nat
  minimum : Option Nat
  supervisor : Option Handoff
  reset : Option Handoff
  deriving Repr, DecidableEq

def requirement (tree : File) (r : Resources) : Option Nat :=
  if SizeBoundApplies r tree.size then
    some (Geometry.leastBytes r.ram.base r.ids.length tree.size)
  else none

/-- By default reserve the prefix through the start of the linked
image. A firmware with another reservation may supply its size. -/
def planFor (tree : File) (r : Resources) (wanted reserve : Option Nat := none) : Proposal :=
  let fw := reserve.getD (Geometry.imageStart - r.ram.base)
  ⟨r,fw,requirement tree r,choose r.required image tree r fw wanted false,
    choose r.required image tree r fw wanted true⟩

def propose (tree : File) (wanted : Option Nat := none) (reserve : Option Nat := none) :
    Option Proposal :=
  (Runtime.discover tree).map fun r => planFor tree r wanted reserve

/-- Only the decoded resources and the file length affect either
proposal. The bank, enabled IDs and their order may all vary. -/
theorem propose_of_read {tree src : File} {r : Resources}
    (read : Runtime.discover tree = some r) (len : tree.size = src.size)
    (wanted reserve : Option Nat) :
    propose tree wanted reserve = some (planFor src r wanted reserve) := by
  rw [propose,read,Option.map_some]
  cases tree
  cases src
  cases len
  rfl

deriving instance Lean.ToExpr for RamBank
deriving instance Lean.ToExpr for Resources
deriving instance Lean.ToExpr for Handoff
deriving instance Lean.ToExpr for Proposal

elab "launch_plan% " src:ident : term => do
  return toExpr (propose (← embedded src))

variable [Board] [Reset.StubWindow] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [MachGS hlc GF] [CurCtx]

/-- An empty answer rules out that mode under the same launch
conditions, without making any claim about other firmware. -/
def SupervisorResult (tree : File) (fw : Nat) (wanted : Option Nat) : Option Handoff → Prop
  | some s => acceptsId wanted s.hid ∧
    SupervisorSafety (GF := GF) image tree s.pa fw s.hid
  | none => ¬ ∃ pa i, LaunchConditions machine image tree pa fw i ∧ acceptsId wanted i

def ResetResult (tree : File) (fw : Nat) (wanted : Option Nat) : Option Handoff → Prop
  | some s => acceptsId wanted s.hid ∧ s.firmware.hid.toNat = s.hid ∧
    s.firmware.blob = s.pa ∧ ResetSafety (GF := GF) image tree fw s.firmware
  | none => ¬ ∃ a : Reset.Args, ResetConditions machine image tree fw a ∧ acceptsId wanted a.hid.toNat

/-- When a number is reported, it is both necessary and sufficient
for every selected enabled ID under the independent platform and
firmware conditions. A missing bound leaves the exact search intact. -/
def MinimumResult (tree : File) (r : Resources) (fw : Nat) : Option Nat → Prop
  | none => ¬ SizeBoundApplies r tree.size
  | some n =>
    r.ram.base % 4096 = 0 → r.ram.size % 4096 = 0 → r.ram.base < Geometry.imageStart →
    Reset.pc.toNat + Reset.size ≤ r.ram.base + fw → r.ram.base + fw ≤ Geometry.imageStart →
    r.ids.Nodup → ∀ hid ∈ r.ids, BankResult (GF := GF) tree r.ram fw hid n

def Result (tree : File) (wanted reserve : Option Nat) : Option Proposal → Prop
  | none => Runtime.discover tree = none
  | some p => Runtime.discover tree = some p.resources ∧
    p.fw = reserve.getD (Geometry.imageStart - p.resources.ram.base) ∧
    p.minimum = requirement tree p.resources ∧
    (p.resources.Covered machine →
      MinimumResult (GF := GF) tree p.resources p.fw p.minimum ∧
      SupervisorResult (GF := GF) tree p.fw wanted p.supervisor ∧
      ResetResult (GF := GF) tree p.fw wanted p.reset)

variable {tree : File} {r : Resources} {wanted reserve : Option Nat}

private theorem minimum_result (file : BootFile tree) (read : Runtime.discover tree = some r)
    (host : r.Covered machine) (fw : Nat) :
    MinimumResult (GF := GF) tree r fw (requirement tree r) := by
  unfold requirement
  split
  · rename_i space
    exact fun base size before lo hi ids _ on => file.bank read space host base size before lo hi ids on
  · exact ‹¬ SizeBoundApplies r tree.size›

private theorem supervisor_result (file : BootFile tree) (read : Runtime.discover tree = some r)
    (host : r.Covered machine) (fw : Nat) :
    SupervisorResult (GF := GF) tree fw wanted (choose r.required image tree r fw wanted false) := by
  cases hit : choose r.required image tree r fw wanted false with
  | some s =>
    have ref : handoff r.required image tree fw wanted = some s := by
      rw [handoff,read]
      exact hit
    exact ⟨(handoff_ok ref).2,file.at_handoff read host ref⟩
  | none =>
    intro possible
    obtain ⟨s,launch⟩ := Option.isSome_iff_exists.mp (handoff_iff.mpr possible)
    have ref := ((handoff_on read).mp launch).2
    rw [handoff,read] at ref
    cases hit.symm.trans ref

private theorem reset_result (file : BootFile tree) (read : Runtime.discover tree = some r)
    (host : r.Covered machine) (fw : Nat) :
    ResetResult (GF := GF) tree fw wanted (choose r.required image tree r fw wanted true) := by
  cases hit : choose r.required image tree r fw wanted true with
  | some s =>
    obtain ⟨ok,accept,small,low,_⟩ := choose_ok read hit
    obtain ⟨launch,id,addr⟩ := encode ok (small rfl) (low rfl)
    exact ⟨accept,id,addr,file.reset ((Resources.reset_on read).mpr ⟨host,launch⟩)⟩
  | none =>
    intro possible
    obtain ⟨a,launch⟩ := Option.isSome_iff_exists.mp (firmware_iff.mpr possible)
    have ref := ((firmware_on read).mp launch).2
    simp [firmware,read,hit] at ref

theorem BootFile.result (file : BootFile tree) :
    Result (GF := GF) tree wanted reserve (propose tree wanted reserve) := by
  unfold propose
  cases read : Runtime.discover tree with
  | none => exact read
  | some r => exact ⟨read,rfl,rfl,fun host =>
      ⟨minimum_result file read host _,supervisor_result file read host _,reset_result file read host _⟩⟩

end M0.FileChecks
