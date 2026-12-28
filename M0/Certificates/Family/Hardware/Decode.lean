import M0.Certificates.Family.Hardware

/-! Decode an external DTB by looking up the fields of the checked
source table. The result agrees with the independent FDT parser. For
encoded hardware the assignments are indexed before filtering CPUs. -/
namespace M0.Runtime.Reloc.Family.CpuTable
open MachCSL Feature Feature.Canonical

set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable {img : Image} {src dt : File} {tree : Fdt.Tree} {n : Fdt.Node}
    (t : CpuTable src) (hw : Hardware)

private theorem cell {k : String} {v : Nat} (a : Agreement (scanMask src) src dt)
    (check : matchesCell src n k v = true) : Fdt.cell dt n k = some v := by
  obtain ⟨fixed,old⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨p,field,out⟩ := (Option.any_eq_true _ _).mp fixed
  have target := beq_iff_eq.mp old
  rw [Fdt.cell,field] at target ⊢
  by_cases w : p.len = 4
  · have clear : (scanMask src).outside p.off 4 := w ▸ of_decide_eq_true out
    simp only [bind,Option.bind,a.word p.off clear] at target ⊢
    exact target
  · simp [guard,w] at target
    cases target

private def entries (dt : File) (xs : List (Nat × Nat)) :=
  (xs.filter (fun x => Raw.on dt x.1)).map fun x => Fdt.word dt x.2

private theorem collect (u : Uniform img src) (parsed : Fdt.parse src = some tree)
    (ok : Raw.compatible src dt = true) :
    tree.children.filterMap (Fdt.hartId dt) =
      entries dt ((tree.children.filter (·.named "cpu")).map key) := by
  have inv := u.inventory
  rw [Raw.inventory,parsed,Option.any_some,Bool.and_eq_true,beq_iff_eq] at inv
  obtain ⟨nodes,pos⟩ := inv
  obtain ⟨agree,fields⟩ := Bool.and_eq_true_iff.mp ok
  have a := Agreement.check agree
  have ids := Raw.collect a _ nodes (by
    intro n hn cpu
    apply List.all_eq_true.mp fields
    rw [Raw.offsets_eq a u.parser,← pos]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hn,cpu⟩))
  rw [ids,Census.ids,entries,List.filter_map,List.map_map]
  apply List.map_congr_left
  intro n hn
  obtain ⟨mem,cpu⟩ := List.mem_filter.mp (List.mem_filter.mp hn).1
  have valid := List.all_eq_true.mp nodes n mem
  simp only [Raw.binding,cpu,Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at valid
  obtain ⟨p,reg,len⟩ := (Option.any_eq_true _ _).mp valid.1.1.1.1.1.2
  simp [key,Fdt.cell,reg,beq_iff_eq.mp len,guard]

theorem positions (u : Uniform img src) (ok : t.Valid) :
    t.rows.map CpuRow.status = offsets src := by
  obtain ⟨tr,parsed,tests⟩ := (Option.any_eq_true _ _).mp ok.2.1
  have inv := u.inventory
  rw [Raw.inventory,parsed,Option.any_some,Bool.and_eq_true,beq_iff_eq] at inv
  have e := congrArg (List.map Prod.fst) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp tests).2)
  rw [List.map_map,List.map_map] at e
  exact e.symm.trans inv.2

/-- Neither the token walk nor the status offsets need to be recomputed
on a target file of the same shape. Only the source supplies locations. -/
def accepts (dt : File) :=
  agrees (scanMask src) src dt && t.rows.all (fun r => Raw.encoded dt r.status)

theorem accepts_iff (u : Uniform img src) (ok : t.Valid) :
    t.accepts dt = true ↔ Raw.compatible src dt = true := by
  rw [accepts,Raw.compatible,Bool.and_eq_true,Bool.and_eq_true]
  apply and_congr_right
  intro agree
  rw [Raw.offsets_eq (Agreement.check agree) u.parser,← t.positions u ok,List.all_map]
  rfl

/-- This expression never parses the target. Its meaning requires the
compatibility check, which excludes malformed status encodings. -/
def extract (dt : File) : Resources :=
  ⟨⟨Fdt.be dt (bank src).start 8,Fdt.be dt ((bank src).start+8) 8⟩,
    entries dt (t.rows.map (fun r => (r.status,r.reg.off)))⟩

/-- Count the disjoint status encodings in a checked table. This bound
comes from the file and requires no limit on the hardware ID namespace. -/
private theorem packed_slots {xs : List Nat} {lo : Nat}
    (bounded : ∀ x ∈ xs, lo ≤ x ∧ x + 5 ≤ src.size)
    (ordered : xs.Pairwise (fun x y => x + 5 ≤ y)) (enough : lo ≤ src.size) :
    lo + 5 * xs.length ≤ src.size := by
  induction xs generalizing lo with
  | nil => simpa using enough
  | cons x xs ih =>
    obtain ⟨first,stop⟩ := bounded x (.head _)
    obtain ⟨here,rest⟩ := List.pairwise_cons.mp ordered
    have tail := ih (fun y mem => ⟨here y mem,(bounded y (.tail _ mem)).2⟩) rest stop
    rw [List.length_cons]
    omega

theorem slot_bytes (u : Uniform img src) (ok : t.Valid) :
    40 + 5 * t.rows.length ≤ src.size := by
  have e := congrArg List.length (t.positions u ok)
  rw [List.length_map] at e
  rw [e]
  obtain ⟨bound,ordered⟩ := ok.1.2.2.2
  exact packed_slots (fun x mem => ⟨(bound x mem).1,(bound x mem).2.1⟩) ordered
    (Nat.le_trans t.clock.header (Nat.le_trans (Nat.le_add_right ..) t.clock.bound))

theorem count_le (hw : Hardware) : (hw.resources t.rows.length).ids.length ≤ t.rows.length := by
  simp only [Hardware.resources,List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem extract_count_le : (t.extract dt).ids.length ≤ t.rows.length := by
  simp only [extract,entries,List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (List.length_map _))

private theorem select_ids (u : Uniform img src) (ok : t.Valid)
    (positions : t.rows.map CpuRow.status = offsets src) :
    entries (t.file hw) (t.rows.map (fun r => (r.status,r.reg.off))) =
      (hw.resources t.rows.length).ids := by
  unfold entries Hardware.resources
  dsimp only
  rw [← ok.2.2.1,List.filter_map,List.filter_map,List.map_map,List.map_map]
  have same : t.rows.filter (fun r => Raw.on (t.file hw) r.status) =
      t.rows.filter (fun r => hw.enabled (index src r.status)) := by
    apply List.filter_congr
    intro r mem
    apply t.enabled hw u ok
    rw [← positions]
    exact List.mem_map_of_mem mem
  simp only [Function.comp_def,same]
  apply List.map_congr_left
  intro r hr
  exact t.word hw ok (x := (r.reg,hw.hartId (index src r.status)))
    (.tail _ (List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,rfl⟩))

/-- The clock is present and reads back exactly, although it does not
affect the decoder's memory and CPU result. -/
theorem timebase (u : Uniform img src) (ok : t.Valid) :
    ((Fdt.parse (t.file hw)).bind fun tr => Fdt.cell (t.file hw) tr.cpus "timebase-frequency") =
      some hw.timebase.toNat := by
  have a := Agreement.check (Bool.and_eq_true_iff.mp (t.compatible hw u ok)).1
  obtain ⟨tr,parsed,tests⟩ := (Option.any_eq_true _ _).mp ok.2.1
  simp only [binds,Bool.and_eq_true] at tests
  obtain ⟨p,prop,h⟩ := (Option.any_eq_true _ _).mp tests.1.2
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have read : Fdt.word (t.file hw) t.clock.off = hw.timebase.toNat :=
    t.word hw ok (x := (t.clock,hw.timebase)) (.head _)
  rw [a.parse u.parser,parsed,Option.bind_some]
  simp [Fdt.cell,prop,h.1,h.2,read,guard]

theorem external (u : Uniform img src) (ok : t.Valid) (accepted : t.accepts dt = true) :
    Runtime.discover dt = some (t.extract dt) := by
  obtain ⟨tr,parsed,tests⟩ := (Option.any_eq_true _ _).mp ok.2.1
  simp only [binds,Bool.and_eq_true,beq_iff_eq] at tests
  obtain ⟨⟨⟨⟨⟨⟨ra,rz⟩,ca⟩,cz⟩,mem⟩,_⟩,keys⟩ := tests
  obtain ⟨p,prop,h⟩ := (Option.any_eq_true _ _).mp mem
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have compat := (t.accepts_iff u ok).mp accepted
  have a := Agreement.check (Bool.and_eq_true_iff.mp compat).1
  have ids := collect u parsed compat
  rw [keys] at ids
  rw [Runtime.discover,a.parse u.parser,parsed,Option.bind_some,Fdt.resources,
    cell a ra,cell a rz,cell a ca,cell a cz,prop,ids]
  simp [guard,h.1,h.2,extract]

theorem decoded (u : Uniform img src) (ok : t.Valid) (fits : hw.encodable) :
    Runtime.discover (t.file hw) = some (hw.resources t.rows.length) := by
  have accepted := (t.accepts_iff u ok).mpr (t.compatible hw u ok)
  obtain ⟨base,size⟩ := t.ram hw ok fits
  rw [t.external u ok accepted,extract,base,size,t.select_ids hw u ok (t.positions u ok)]
  rfl

end M0.Runtime.Reloc.Family.CpuTable
