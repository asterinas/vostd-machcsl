import M0.Certificates.Family.Copy
import M0.Safety.Report

/-! An accepted raw file can be reconstructed from its hardware
assignment and its skipped payloads. Equality concerns every byte in
the file. The packing of the unused tail of the last chunk is immaterial. -/
namespace M0.Runtime.Reloc.Family
open MachCSL Feature

set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

/-- The length and all bytes visible through the binary file API. -/
def SameBytes (dt other : File) : Prop :=
  dt.size = other.size ∧ ∀ i, dt.byte i = other.byte i

namespace CpuTable
variable {img : Image} {src dt other : File}
    (t : CpuTable src) (u : Uniform img src) (ok : t.Valid)

private def fieldAt (n : Fdt.Node) (k : String) : List Hole :=
  ((n.get k).map fun x => Hole.mk x.off x.len).toList

private def nodeFields (n : Fdt.Node) :=
  if n.named "cpu" then regSlots n ++ fieldAt n "status" else []

private def keyFields (k : Nat × Nat) : List Hole := [⟨k.2,4⟩,⟨k.1,5⟩]

private theorem fields_of_nodes (ns : List Fdt.Node)
    (valid : ns.all (Raw.binding src) = true) :
    ns.flatMap nodeFields = ((ns.filter (·.named "cpu")).map key).flatMap keyFields := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [List.all_cons,Bool.and_eq_true] at valid
    rw [List.flatMap_cons,ih valid.2,List.filter_cons]
    by_cases cpu : n.named "cpu" = true
    · have good := valid.1
      simp only [Raw.binding,cpu,Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at good
      obtain ⟨s,st,len⟩ := (Option.any_eq_true _ _).mp good.1.1.1.1.1.1
      obtain ⟨r,reg,w⟩ := (Option.any_eq_true _ _).mp good.1.1.1.1.1.2
      have same := Raw.register_layout (Agreement.refl _ _) w
      rcases same with width | ⟨width,_⟩ <;>
        simp [nodeFields,regSlots,regSlot,fieldAt,key,keyFields,Census.position,cpu,st,reg,
          beq_iff_eq.mp len,width]
    · simp [nodeFields,cpu]

include u ok in
private theorem fields_eq :
    cpuFields src true = ⟨t.clock.off,4⟩ ::
      t.rows.flatMap fun r => [⟨r.reg.off,4⟩,⟨r.status,5⟩] := by
  obtain ⟨tr,parsed,tests⟩ := (Option.any_eq_true _ _).mp ok.2.1
  simp only [binds,Bool.and_eq_true,beq_iff_eq] at tests
  obtain ⟨q,prop,clock⟩ := (Option.any_eq_true _ _).mp tests.1.2
  simp only [Bool.and_eq_true,beq_iff_eq] at clock
  have inv := u.inventory
  rw [Raw.inventory,parsed,Option.any_some,Bool.and_eq_true] at inv
  rw [cpuFields,parsed]
  change fieldAt tr.cpus "timebase-frequency" ++ tr.children.flatMap nodeFields = _
  rw [fields_of_nodes _ inv.1,tests.2,List.flatMap_map,fieldAt,prop]
  simp [clock.1,clock.2,keyFields]

include ok in
theorem packed_file (hw : Hardware) : Edit.packed (t.file hw) := by
  unfold file configure
  generalize Canonical.offsets src = offsets
  induction offsets with
  | nil => exact Setting.packed hw.ram (t.settings hw) ok.1.1
  | cons i is ih => exact Edit.packed_write ih _ _ _

private theorem field_bytes {i n j : Nat}
    (same : Fdt.be dt i n = Fdt.be other i n) (inField : ¬ (Hole.mk i n).outside j 1) :
    dt.byte j = other.byte j := by
  simp only [Hole.outside] at inField
  have h := bytes_of_be same (j - i) (by omega)
  rwa [show i+(j - i) = j by omega] at h

include u ok in
private theorem status_bytes (accepted : t.accepts dt = true) {r : CpuRow src}
    (mem : r ∈ t.rows) {j : Nat} (inside : ¬ (Hole.mk r.status 5).outside j 1) :
    dt.byte j = (paint src r.status (Raw.on dt r.status)).byte j := by
  have pos : r.status ∈ Canonical.offsets src := by
    rw [← t.positions u ok]
    exact List.mem_map_of_mem mem
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp accepted).2 r mem
  have read := Raw.hit_of_encoded valid (u.samples _ pos)
  simp only [hit,StatusWidth.size,List.all_eq_true,List.mem_range,beq_iff_eq] at read
  simp only [Hole.outside] at inside
  have h := (read (j-r.status) (by omega)).symm
  rwa [show r.status+(j-r.status) = j by omega] at h

include u ok in
private theorem hardware_byte (a : t.accepts dt = true) (b : t.accepts other = true)
    (eq : t.report dt = t.report other) (j : Nat)
    (out : (Payloads.mask src).outside j 1) :
    dt.byte j = other.byte j := by
  have lo := congrArg (fun r => r.ram.base) eq
  have hi := congrArg (fun r => r.ram.size) eq
  have clock := congrArg Report.timebase eq
  have slots := congrArg Report.slots eq
  simp only [report,List.map_inj_left,Prod.mk.injEq] at slots
  by_cases before : (Hole.mk (bank src).start (Fdt.memoryWidths src).address.bytes).outside j 1
  case neg => exact field_bytes lo before
  by_cases after : (Hole.mk ((bank src).start + (Fdt.memoryWidths src).address.bytes)
      (Fdt.memoryWidths src).size.bytes).outside j 1
  case neg => exact field_bytes hi after
  by_cases clear : (scanMask src).outside j 1
  · have h := Agreement.check (Bool.and_eq_true_iff.mp ((t.accepts_iff u ok).mp a)).1
    have k := Agreement.check (Bool.and_eq_true_iff.mp ((t.accepts_iff u ok).mp b)).1
    exact (h.byte j clear).trans (k.byte j clear).symm
  have overlap : ¬ ∀ f ∈ cpuFields src true, f.outside j 1 := by
    intro missed
    apply clear
    constructor
    · change (Hole.mk (bank src).start (Fdt.memoryWidths src).length).outside j 1
      rw [Fdt.Widths.length]
      simp only [Hole.outside] at before after ⊢
      omega
    intro f mem
    rcases List.mem_append.mp mem with h|h
    · exact missed _ h
    exact out.2 _ h
  rw [t.fields_eq u ok] at overlap
  obtain ⟨f,h⟩ := Classical.not_forall.mp overlap
  obtain ⟨mem,inside⟩ := Classical.not_forall.mp h
  rcases List.mem_cons.mp mem with rfl|inRows
  · exact field_bytes clock inside
  obtain ⟨r,hr,hf⟩ := List.mem_flatMap.mp inRows
  obtain ⟨reg,status⟩ := slots r hr
  rcases List.mem_cons.mp hf with rfl|rest
  · exact field_bytes reg inside
  obtain rfl := List.mem_singleton.mp rest
  rw [t.status_bytes u ok a hr inside,t.status_bytes u ok b hr inside,status]

/-- All unmasked bytes agree with the template. Copying the skipped
payloads fills in the remaining differences from the input. -/
def reconstruct (dt : File) (bounds : Payloads.Copyable src) : File :=
  t.rebuild dt (Payloads.capture dt bounds)

include u ok in
theorem reconstructs (bounds : Payloads.Copyable src) (accepted : t.accepts dt = true) :
    SameBytes (t.reconstruct dt bounds) dt := by
  let hw := t.recover dt
  have other := (t.accepts_iff u ok).mpr (t.compatible hw u ok)
  have size := (Agreement.check (Bool.and_eq_true_iff.mp accepted).1).size
  refine ⟨(Payloads.size _ _).trans ((t.size hw ok).trans size.symm),?_⟩
  intro i
  exact (Payloads.capture_byte (dt := dt) (t.packed_file ok hw) (t.size hw ok) bounds i).trans
    (by split
        · exact t.hardware_byte u ok other accepted (t.reencode u ok dt) i (by assumption)
        rfl)

private theorem transfer (same : SameBytes other dt) (accepted : t.accepts other = true) :
    t.accepts dt = true := by
  obtain ⟨agree,enc⟩ := Bool.and_eq_true_iff.mp accepted
  have a := Agreement.check agree
  have b : Agreement (scanMask src) src dt :=
    ⟨same.1.symm.trans a.size,fun i hi => (same.2 i).symm.trans (a.header i hi),
      fun i hi out => (same.2 i).symm.trans (a.bytes i hi out)⟩
  refine Bool.and_eq_true_iff.mpr ⟨b.agrees,List.all_eq_true.mpr ?_⟩
  intro r hr
  have eq : Fdt.cstr other r.status 5 = Fdt.cstr dt r.status 5 :=
    Census.stringEq (fun j _ => same.2 _)
  simpa only [Raw.encoded,Raw.on,eq] using List.all_eq_true.mp enc r hr

include u ok in
/-- Necessity and sufficiency for the raw-file check, including files
produced by third parties. There is no membership condition on the
hardware beyond the field widths. The separate launch theorem checks
whether the resulting configuration can actually boot. -/
theorem compatible_iff_generated (bounds : Payloads.Copyable src) :
    Raw.compatible src dt = true ↔
      ∃ hw : Hardware, hw.encodable (Fdt.memoryWidths src) ∧
        ∃ xs : List (Payloads.Update src), SameBytes (t.patched hw xs) dt := by
  rw [← t.accepts_iff u ok]
  constructor
  · intro h
    exact ⟨t.recover dt,t.recover_encodable dt,Payloads.capture dt bounds,
      t.reconstructs u ok bounds h⟩
  rintro ⟨hw,_,xs,same⟩
  exact t.transfer same ((t.accepts_iff u ok).mpr (u.patched (t.compatible hw u ok) xs))

end CpuTable
end M0.Runtime.Reloc.Family
