import Verification.M0.DirectMap
import Verification.M0.External

/-! Link a checked DTB plan to the direct-map checkpoint reached by
the selected boot mode. Either mode uses its own reported placement,
hart ID and firmware reservation. The two choices can differ. -/
namespace M0.FileChecks
open MachCSL M0.Runtime M0.Runtime.DtbPlacement Kspace.Table
open M0.Artifact (image)

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

variable [Board] {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [MachGS hlc GF] [CurCtx]

instance (b : BootConfig) : Decidable (DirectReady b) :=
  decidable_of_iff (Kspace.Table.Boot.active b ∧
    Kspace.Table.Boot.Writable (Kspace.Refill.block b) ∧ Kspace.Table.Boot.enough b = true ∧
    b.limit.toNat < 2^39) ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
      fun h => ⟨h.active,h.writable,h.enough,h.small⟩⟩

/-- The reporting tool tests the configuration built from the decoded resources.
The chosen placement produces the very same configuration on both routes. -/
theorem LogSafety.directAtChoice [Reset.StubWindow] {tree : File} (log : LogSafety (GF := GF) tree)
    {r : Resources} {fw : Nat} {wanted : Option Nat} {resetMode : Bool} {s : DtbPlacement.Handoff}
    (read : Runtime.discover tree = some r) (host : r.Covered machine)
    (chosen : DtbPlacement.choose r.required image tree r fw wanted resetMode = some s)
    (ready : DirectReady (r.config tree s.pa fw)) :
    (∃ (t : Selection machine tree s.pa fw s.hid) (n : Nat),
      t.input.kernelTo t.index image (directPoint (GF := GF) t.input t.index n)
        Input.logConfig (directResume t.input t.index)) ∧
    (resetMode = true →
      ∃ (t : Selection machine tree s.firmware.blob fw s.firmware.hid.toNat) (n : Nat),
        t.input.resetEntry t.index s.firmware image (directPoint (GF := GF) t.input t.index n)
          Input.logConfig (directResume t.input t.index)) := by
  obtain ⟨ok,_,small,low,_⟩ := DtbPlacement.choose_ok read chosen
  have launch := (Resources.launch_on read).mpr ⟨host,ok⟩
  have same {pa : PAddr} (i : Input machine tree pa fw) (eq : pa = s.pa) :
      DirectReady i.config := by
    unfold Input.config
    rw [Option.some.inj (i.decoded.symm.trans read),eq]
    exact ready
  constructor
  · obtain ⟨t,elf,_,geo⟩ := launch
    exact ⟨t,log.directKernel t elf geo (same t.input rfl)⟩
  intro mode
  obtain ⟨⟨t,args,elf,geo⟩,_,addr⟩ := DtbPlacement.encode launch (small mode) (low mode)
  exact ⟨t,log.directReset t args elf geo (same t.input addr)⟩

def DirectAt (tree : File) (fw : Nat) (s : Handoff) (reset : Bool) (pc : PAddr) : Prop :=
  if reset then
    s.firmware.hid.toNat = s.hid ∧ s.firmware.blob = s.pa ∧
    ∃ (t : Selection machine tree s.firmware.blob fw s.firmware.hid.toNat) (n : Nat),
      (directPoint (GF := GF) t.input t.index n).pc = pc ∧
      t.input.resetEntry t.index s.firmware image (directPoint (GF := GF) t.input t.index n)
        Input.logConfig (directResume t.input t.index)
  else
    ∃ (t : Selection machine tree s.pa fw s.hid) (n : Nat),
      (directPoint (GF := GF) t.input t.index n).pc = pc ∧
      t.input.kernelTo t.index image (directPoint (GF := GF) t.input t.index n)
        Input.logConfig (directResume t.input t.index)

/-- A reported placement reaches the boundary computed from the decoded
resources when the board covers them and the mapping allocation succeeds. -/
theorem BootFile.directPlan [Reset.StubWindow] {tree : File} {wanted reserve : Option Nat}
    {p : Proposal} {s : Handoff} (file : BootFile tree)
    (plan : propose tree wanted reserve = some p) (host : p.resources.Covered machine)
    (reset : Bool) (picked : (if reset then p.reset else p.supervisor) = some s)
    (ready : DirectReady (p.resources.config tree s.pa p.fw)) :
    acceptsId wanted s.hid ∧
      DirectAt (GF := GF) tree p.fw s reset (Boot.Linear.Fill.selectionPC (p.resources.config tree s.pa p.fw)) := by
  obtain ⟨r,read,rfl⟩ := Option.map_eq_some_iff.mp plan
  let fw := reserve.getD (Geometry.imageStart - r.ram.base)
  have chosen : choose r.required image tree r fw wanted reset = some s := by
    cases reset <;> exact picked
  obtain ⟨ok,id,small,low,_⟩ := choose_ok read chosen
  obtain ⟨supervisor,stub⟩ := (file.log (GF := GF)).directAtChoice read host chosen ready
  have boundary {pa : PAddr} {hid : Nat} (t : Selection machine tree pa fw hid)
      (n : Nat) (same : pa = s.pa) :
      (directPoint (GF := GF) t.input t.index n).pc =
        Boot.Linear.Fill.selectionPC (r.config tree s.pa fw) := by
    change Boot.Linear.Fill.selectionPC (t.input.resources.config tree pa fw) = _
    rw [Option.some.inj (t.input.decoded.symm.trans read),same]
  refine ⟨id,?_⟩
  cases reset with
  | false =>
    obtain ⟨t,n,run⟩ := supervisor
    exact ⟨t,n,boundary t n rfl,run⟩
  | true =>
    obtain ⟨_,hid,pa⟩ := encode ok (small rfl) (low rfl)
    obtain ⟨t,n,run⟩ := stub rfl
    exact ⟨hid,pa,t,n,boundary t n pa,run⟩

/-- Pair the general planner result with the exact PC reported for each
eligible direct-map continuation. An unsuccessful plan or an ineligible
configuration still has the original planner result. -/
structure CheckedPlan [Reset.StubWindow] (tree : File) (wanted reserve : Option Nat)
    (plan : Option Proposal) : Prop where
  result : Result (GF := GF) tree wanted reserve plan
  direct : ∀ {p : Proposal}, plan = some p → p.resources.Covered machine →
    ∀ (reset : Bool) {s : Handoff}, (if reset then p.reset else p.supervisor) = some s →
      DirectReady (p.resources.config tree s.pa p.fw) →
      DirectAt (GF := GF) tree p.fw s reset (Boot.Linear.Fill.selectionPC (p.resources.config tree s.pa p.fw))

theorem BootFile.report [Reset.StubWindow] {tree : File} {initial : Option Proposal}
    (file : BootFile tree) (checked : propose tree = initial) (wanted reserve : Option Nat) :
    CheckedPlan (GF := GF) tree wanted reserve (replan tree initial wanted reserve) := by
  refine ⟨file.request checked wanted reserve,?_⟩
  intro p hp host reset s pick ready
  exact (file.directPlan (GF := GF) ((replan_eq checked wanted reserve).trans hp)
    host reset pick ready).2

end M0.FileChecks
