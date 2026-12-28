import M0.DeviceTree.Capacity
import M0.Safety.Hardware

/-! Recover every slot, including disabled IDs, and the clock from a
matching file. A table lookup is compared to the actual node bindings
in the independent FDT parser. Filtering the report gives exactly the
resources used in the launch theorem. -/
namespace M0.Runtime.Reloc.Family
open MachCSL Feature

set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

structure Report where
  ram : RamBank
  timebase : Nat
  slots : List (Nat × Bool)
  deriving Repr, DecidableEq

def Report.resources (r : Report) : Resources :=
  ⟨r.ram,(r.slots.filter Prod.snd).map Prod.fst⟩

def Hardware.report (hw : Hardware) (n : Nat) : Report :=
  ⟨hw.ram,hw.timebase.toNat,(List.range n).map fun i => ((hw.hartId i).toNat,hw.enabled i)⟩

theorem Hardware.report_resources (hw : Hardware) (n : Nat) :
    (hw.report n).resources = hw.resources n := by
  simp [Hardware.report,Report.resources,Hardware.resources,List.filter_map,Function.comp_def]

/-- Retain optional results so a missing or malformed property cannot
silently become a zero clock, a disabled hart or a default ID. -/
def observations (dt : File) :=
  (Fdt.parse dt).map fun tr =>
    (Fdt.cell dt tr.cpus "timebase-frequency",
     (tr.children.filter (·.named "cpu")).map fun node =>
       (Fdt.cell dt node "reg",Fdt.stringProp dt node "status"))

def Report.fields (r : Report) :=
  (some r.timebase,r.slots.map fun x => (some x.1,some (Raw.label x.2)))

namespace CpuTable

variable {img : Image} {src dt : File}
    (t : CpuTable src) (u : Uniform img src) (ok : t.Valid)

/-- Only fixed-width reads at the checked positions in the source. -/
def report (dt : File) : Report :=
  ⟨(t.extract dt).ram,Fdt.word dt t.clock.off,
    t.rows.map fun row => (Fdt.word dt row.reg.off,Raw.on dt row.status)⟩

theorem report_resources : (t.report dt).resources = t.extract dt := by
  change Resources.mk _ _ = Resources.mk _
    (((t.rows.map (fun r => (r.status,r.reg.off))).filter fun x => Raw.on dt x.1).map
      fun x => Fdt.word dt x.2)
  simp only [report,List.filter_map,List.map_map,Function.comp_def]
  rfl

include u ok in
theorem report_file (hw : Hardware) (enc : hw.encodable) :
    t.report (t.file hw) = hw.report t.rows.length := by
  obtain ⟨base,size⟩ := t.ram hw ok enc
  have clock : Fdt.word (t.file hw) t.clock.off = hw.timebase.toNat :=
    t.word hw ok (x := (t.clock,hw.timebase)) (.head _)
  simp only [report,extract,Hardware.report,base,size,clock,← ok.2.2.1,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  have mem : x.status ∈ Canonical.offsets src := by
    rw [← t.positions u ok]
    exact List.mem_map_of_mem hx
  have reg : Fdt.word (t.file hw) x.reg.off = (hw.hartId (index src x.status)).toNat :=
    t.word hw ok (x := (x.reg,hw.hartId (index src x.status))) (.tail _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
  simp only [Function.comp_def,reg,t.enabled hw u ok mem]

include u ok in
theorem report_external (accepted : t.accepts dt = true) :
    Runtime.discover dt = some (t.report dt).resources ∧
      observations dt = some (t.report dt).fields := by
  refine ⟨by rw [t.report_resources]; exact t.external u ok accepted,?_⟩
  obtain ⟨tr,parsed,tests⟩ := (Option.any_eq_true _ _).mp ok.2.1
  simp only [binds,Bool.and_eq_true,beq_iff_eq] at tests
  obtain ⟨q,prop,clock⟩ := (Option.any_eq_true _ _).mp tests.1.2
  simp only [Bool.and_eq_true,beq_iff_eq] at clock
  have compat := (t.accepts_iff u ok).mp accepted
  obtain ⟨agree,codes⟩ := Bool.and_eq_true_iff.mp compat
  have a := Agreement.check agree
  have inv := u.inventory
  rw [Raw.inventory,parsed,Option.any_some,Bool.and_eq_true,beq_iff_eq] at inv
  rw [Raw.offsets_eq a u.parser,← inv.2,List.all_eq_true] at codes
  have read : Fdt.cell dt tr.cpus "timebase-frequency" = some (Fdt.word dt t.clock.off) := by
    simp [Fdt.cell,prop,clock.1,clock.2,guard]
  rw [observations,a.parse u.parser,parsed,Option.map_some,read]
  let decode := fun x : Nat × Nat => (some (Fdt.word dt x.2),some (Raw.label (Raw.on dt x.1)))
  have eq : (t.report dt).fields.2 = (t.rows.map fun r => (r.status,r.reg.off)).map decode := by
    simp only [Report.fields,report,List.map_map,Function.comp_def,decode]
  refine congrArg some (Prod.ext rfl ?_)
  rw [eq,← tests.2,List.map_map]
  apply List.map_congr_left
  intro n hn
  have code := codes (Census.position n) (List.mem_map_of_mem hn)
  obtain ⟨mem,cpu⟩ := List.mem_filter.mp hn
  have good := List.all_eq_true.mp inv.1 n mem
  simp only [Raw.binding,cpu,Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at good
  obtain ⟨s,st,len⟩ := (Option.any_eq_true _ _).mp good.1.1.1.1.1.1
  obtain ⟨r,reg,w⟩ := (Option.any_eq_true _ _).mp good.1.1.1.1.1.2
  have status : Fdt.stringProp dt n "status" = some (Raw.label (Raw.on dt (Census.position n))) := by
    have value := beq_iff_eq.mp code
    simp only [Census.position,st,Option.getD_some] at value ⊢
    rw [Fdt.stringProp,st]
    simpa only [bind,Option.bind,beq_iff_eq.mp len] using value
  simp [status,decode,key,Fdt.cell,reg,beq_iff_eq.mp w,guard]

/-- A representative assignment for the finite slots in this table.
Values outside the table cannot be read and are filled with zeros. -/
def recover (dt : File) : Hardware :=
  let r := t.report dt
  let slot := fun i : Nat => r.slots[i]?.getD (0,false)
  ⟨r.ram,BitVec.ofNat 32 r.timebase,fun i => BitVec.ofNat 32 (slot i).1,fun i => (slot i).2⟩

theorem recover_encodable (dt : File) : (t.recover dt).encodable :=
  ⟨Fdt.be_lt dt (bank src).start 8,Fdt.be_lt dt ((bank src).start+8) 8⟩

theorem recover_report (dt : File) :
    (t.recover dt).report t.rows.length = t.report dt := by
  have clock : (t.report dt).timebase < 2^32 := Fdt.be_lt dt t.clock.off 4
  have bound : ∀ x ∈ (t.report dt).slots, x.1 < 2^32 := by
    intro x hx
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp hx
    exact Fdt.be_lt dt row.reg.off 4
  simp only [Hardware.report,recover,BitVec.toNat_ofNat,Nat.mod_eq_of_lt clock]
  congr 1
  apply List.ext_getElem
  · simp
  intro i h k
  change i < (t.report dt).slots.length at k
  have id := bound _ (List.getElem_mem k)
  rw [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem k,Option.getD_some,
    Nat.mod_eq_of_lt id]
  rfl

theorem recover_resources (dt : File) :
    (t.recover dt).resources t.rows.length = t.extract dt := by
  rw [← Hardware.report_resources,t.recover_report,t.report_resources]

include u ok in
theorem reencode (dt : File) :
    t.report (t.file (t.recover dt)) = t.report dt := by
  rw [t.report_file u ok _ (t.recover_encodable dt),t.recover_report]

/-- A property of the source offsets only. It also protects the
timebase and the IDs of inactive CPUs from the payload editor. -/
def reportClear : Prop :=
  let guard := Payloads.mask src
  guard.outside (bank src).start 16 ∧ guard.outside t.clock.off 4 ∧
    ∀ r ∈ t.rows, guard.outside r.reg.off 4 ∧ guard.outside r.status 5

instance : Decidable t.reportClear := by unfold reportClear; dsimp; infer_instance

theorem report_patch (clear : t.reportClear) (xs : List (Payloads.Update src)) :
    t.report (Payloads.patch dt xs) = t.report dt := by
  have a : Agreement (Payloads.mask src) dt (Payloads.patch dt xs) := by
    induction xs with
    | nil => exact Agreement.refl _ _
    | cons x xs ih => exact ih.write x.allowed x.header x.value
  obtain ⟨ram,clock,rows⟩ := clear
  have base : Fdt.be (Payloads.patch dt xs) (bank src).start 8 =
      Fdt.be dt (bank src).start 8 :=
    Edit.be_eq (fun j hj => a.byte _ (Mask.sub ram (by omega)))
  have size : Fdt.be (Payloads.patch dt xs) ((bank src).start+8) 8 =
      Fdt.be dt ((bank src).start+8) 8 := by
    apply Edit.be_eq
    intro j hj
    rw [Nat.add_assoc]
    exact a.byte _ (Mask.sub ram (by omega))
  simp only [report,extract,base,size,a.word t.clock.off clock]
  congr 1
  apply List.map_congr_left
  intro row mem
  obtain ⟨reg,status⟩ := rows row mem
  have eq : Fdt.cstr (Payloads.patch dt xs) row.status 5 = Fdt.cstr dt row.status 5 :=
    Census.stringEq (fun j hj => a.byte _ (Mask.sub status hj))
  rw [a.word row.reg.off reg,Raw.on,eq]
  rfl

include u ok in
theorem readback (clear : t.reportClear) (hw : Hardware) (enc : hw.encodable)
    (xs : List (Payloads.Update src)) :
    Runtime.discover (t.patched hw xs) = some (hw.resources t.rows.length) ∧
      observations (t.patched hw xs) = some (hw.report t.rows.length).fields := by
  have accepted := (t.accepts_iff u ok).mpr (u.patched (t.compatible hw u ok) xs)
  have h := t.report_external u ok accepted
  rwa [t.report_patch clear,t.report_file u ok hw enc,Hardware.report_resources] at h

/-- Fill the template from the target's hardware values. The optional
edits may replace unrelated properties, so byte equality is not expected. -/
def rebuild (dt : File) (xs : List (Payloads.Update src)) :=
  t.patched (t.recover dt) xs

include u ok in
theorem rebuild_eq (clear : t.reportClear) (accepted : t.accepts dt = true)
    (xs : List (Payloads.Update src)) :
    t.accepts (t.rebuild dt xs) = true ∧ (t.rebuild dt xs).size = dt.size ∧
    t.report (t.rebuild dt xs) = t.report dt ∧
    Runtime.discover (t.rebuild dt xs) = Runtime.discover dt ∧
    observations (t.rebuild dt xs) = observations dt := by
  have old := (t.accepts_iff u ok).mp accepted
  have size := (Agreement.check (Bool.and_eq_true_iff.mp old).1).size
  have new : t.accepts (t.rebuild dt xs) = true :=
    (t.accepts_iff u ok).mpr (u.patched (t.compatible (t.recover dt) u ok) xs)
  have same : t.report (t.rebuild dt xs) = t.report dt :=
    (t.report_patch clear xs).trans (t.reencode u ok dt)
  obtain ⟨a,b⟩ := t.report_external u ok new
  obtain ⟨c,d⟩ := t.report_external u ok accepted
  rw [same] at a b
  exact ⟨new,(Payloads.size _ xs).trans ((t.size _ ok).trans size.symm),same,
    a.trans c.symm,b.trans d.symm⟩

end CpuTable
end M0.Runtime.Reloc.Family
