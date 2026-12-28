import M0.Safety.Choose

/-! A constructive decision procedure for physical handoff. Search
only the decoded ID list. Its order need not coincide with the numeric
order, and a reset skips IDs outside the ADDI range. -/
namespace M0.Runtime.DtbPlacement
open MachCSL

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

structure Handoff where
  pa : PAddr
  hid : Nat
  deriving DecidableEq, Repr

def acceptsId (wanted : Option Nat) (hid : Nat) : Prop := wanted = none ∨ wanted = some hid

instance (wanted : Option Nat) (hid : Nat) : Decidable (acceptsId wanted hid) := by
  unfold acceptsId
  infer_instance

def allowed (wanted : Option Nat) (reset : Bool) (hid : Nat) :=
  decide (acceptsId wanted hid ∧ (reset = true → hid < 2^11))

/-- The same chooser can use resources read from a certified table or
the original parser. Its validity theorem needs the decoding equality. -/
def choose (m : MachineConfig) (img : Image) (dt : File) (r : Resources)
    (fw : Nat) (wanted : Option Nat) (reset : Bool) : Option Handoff := do
  let hid ← r.ids.find? (allowed wanted reset)
  let pa := first img dt r fw
  guard (reset = true → pa.toNat < 2^32)
  guard (r.Fits m img dt pa fw hid)
  return ⟨pa,hid⟩

/-- Omit the requested ID to select the first eligible hart. -/
def handoff (m : MachineConfig) (img : Image) (dt : File) (fw : Nat) (wanted : Option Nat := none) :=
  (discover dt).bind fun r => choose m img dt r fw wanted false

def Handoff.firmware (s : Handoff) := Reset.forBoot s.hid s.pa

def firmware (m : MachineConfig) (img : Image) (dt : File) (fw : Nat) (wanted : Option Nat := none) :=
  ((discover dt).bind fun r => choose m img dt r fw wanted true).map Handoff.firmware

variable {m : MachineConfig} {img : Image} {dt : File} {r : Resources} {fw hid : Nat}
    {wanted : Option Nat} {reset : Bool} {s : Handoff} {a : Reset.Args}

theorem choose_ok (read : discover dt = some r)
    (hit : choose m img dt r fw wanted reset = some s) :
    LaunchConditions m img dt s.pa fw s.hid ∧ acceptsId wanted s.hid ∧
    (reset = true → s.hid < 2^11) ∧ (reset = true → s.pa.toNat < 2^32) ∧
    s.pa = first img dt r fw := by
  obtain ⟨id,pick,rest⟩ := Option.bind_eq_some_iff.mp hit
  have good := List.find?_some pick
  unfold allowed at good
  have idok := of_decide_eq_true good
  obtain ⟨_,low,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,fits,e⟩ := Option.bind_eq_some_iff.mp rest
  cases e
  rw [guard] at low fits
  split at low <;> try contradiction
  split at fits <;> try contradiction
  rename_i hlow hfits
  exact ⟨(Resources.launch_iff read rfl).mpr hfits,idok.1,idok.2,hlow,rfl⟩

private theorem found {xs : List Nat} (mem : hid ∈ xs) (good : allowed wanted reset hid = true) :
    ∃ id, xs.find? (allowed wanted reset) = some id := by
  cases e : xs.find? (allowed wanted reset) with
  | some i => exact ⟨_,rfl⟩
  | none =>
    have bad := List.find?_eq_none.mp e hid mem
    simp [good] at bad

theorem choose_complete (read : discover dt = some r)
    (ok : LaunchConditions m img dt (first img dt r fw) fw hid)
    (accept : acceptsId wanted hid) (small : reset = true → hid < 2^11)
    (low : reset = true → (first img dt r fw).toNat < 2^32) :
    ∃ s, choose m img dt r fw wanted reset = some s := by
  obtain ⟨p,distinct,present,sup,active,elf,stub,geo⟩ := (Resources.launch_iff read rfl).mp ok
  obtain ⟨id,pick⟩ := found active (show allowed wanted reset hid = true from
    decide_eq_true ⟨accept,small⟩)
  have fit : r.Fits m img dt (first img dt r fw) fw id :=
    ⟨p,distinct,present,sup,List.mem_of_find?_eq_some pick,elf,stub,geo⟩
  refine ⟨⟨first img dt r fw,id⟩,Option.bind_eq_some_iff.mpr ⟨_,pick,?_⟩⟩
  refine Option.bind_eq_some_iff.mpr ⟨(),?_,Option.bind_eq_some_iff.mpr ⟨(),?_,rfl⟩⟩
  · rw [guard,ite_eq_left low]
    rfl
  · rw [guard,ite_eq_left fit]
    rfl

theorem handoff_ok (hit : handoff m img dt fw wanted = some s) :
    LaunchConditions m img dt s.pa fw s.hid ∧ acceptsId wanted s.hid := by
  obtain ⟨_,read,hit⟩ := Option.bind_eq_some_iff.mp hit
  have out := choose_ok read hit
  exact ⟨out.1,out.2.1⟩

theorem firmware_ok (hit : firmware m img dt fw wanted = some a) :
    ResetConditions m img dt fw a ∧ acceptsId wanted a.hid.toNat := by
  obtain ⟨s,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨_,read,hit⟩ := Option.bind_eq_some_iff.mp chosen
  obtain ⟨launch,allowed,h,p,_⟩ := choose_ok read hit
  obtain ⟨ok,eq,_⟩ := encode launch (h rfl) (p rfl)
  unfold Handoff.firmware
  rw [eq]
  exact ⟨ok,allowed⟩

theorem handoff_iff :
    (handoff m img dt fw wanted).isSome = true ↔
      ∃ pa hid, LaunchConditions m img dt pa fw hid ∧ acceptsId wanted hid := by
  constructor
  · intro ok
    obtain ⟨s,hit⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨s.pa,s.hid,handoff_ok hit⟩
  rintro ⟨pa,id,ok,accept⟩
  have h := ok
  obtain ⟨s,_⟩ := ok
  have read := s.input.decoded
  obtain ⟨out,hit⟩ := choose_complete (reset := false) read ((first_iff read).mpr ⟨_,h⟩)
    accept (by simp) (by simp)
  simp [handoff,read,hit]

theorem firmware_iff :
    (firmware m img dt fw wanted).isSome = true ↔
      ∃ a : Reset.Args, ResetConditions m img dt fw a ∧ acceptsId wanted a.hid.toNat := by
  constructor
  · intro ok
    obtain ⟨a,hit⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨a,firmware_ok hit⟩
  rintro ⟨a,ok,accept⟩
  obtain ⟨s,_⟩ := ResetConditions.launch_iff.mp ok
  have read := s.input.decoded
  obtain ⟨launch,h,p⟩ := (reset_iff (m := m) (img := img) (fw := fw) read).mpr ⟨a,ok,rfl⟩
  obtain ⟨out,hit⟩ := choose_complete (reset := true) read launch accept (fun _ => h) (fun _ => p)
  simp [firmware,read,hit]

end M0.Runtime.DtbPlacement
