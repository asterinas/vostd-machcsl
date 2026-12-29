import M0.Certificates.Family.Raw

/-! Decode the enabled hart list of an external DTB. The independent
resource parser reads each ID from the target reg cell. Its result has
exactly the length used in the ISA loop and the allocation proof. -/

namespace M0.Runtime.Reloc.Family.Raw
open MachCSL Feature Feature.Canonical

set_option maxHeartbeats 3200000
set_option maxRecDepth 32768

/-- Editing the low word cannot turn a two-cell ID into a value
outside the kernel's u32 range. The high bytes must stay unmasked. -/
def register (src : File) (p : Fdt.Field) : Bool :=
  decide (RegLayout src p ∧ (p.len = 8 → (scanMask src).outside p.off 4))

theorem register_layout {src dt : File} {p : Fdt.Field}
    (a : Agreement (scanMask src) src dt) (ok : register src p = true) :
    RegLayout dt p := by
  obtain ⟨valid,fixed⟩ := of_decide_eq_true ok
  rcases valid with h | ⟨w,zero⟩
  · exact .inl h
  exact .inr ⟨w,(a.word _ (fixed w)).trans zero⟩

/-- Check the static bindings of a CPU. No hart ID or choice of status
is fixed. Non-CPU nodes, including the topology, contribute no IDs. -/
def binding (src : File) (node : Fdt.Node) :=
  if !node.named "cpu" then true else
    (node.get "status").any (fun p => p.len == 5) &&
    (node.get "reg").any (register src) &&
    (scanMask src).fixed node "mmu-type" && (scanMask src).fixed node "device_type" &&
    (Fdt.stringProp src node "mmu-type").isSome &&
    Fdt.stringProp src node "mmu-type" != some (Fdt.ascii "riscv,none") &&
    Fdt.stringProp src node "device_type" == some (Fdt.ascii "cpu")

def inventory (src : File) :=
  (Fdt.parse src).any fun t =>
    t.children.all (binding src) &&
    (t.children.filter (·.named "cpu")).map Census.position == offsets src

variable {src dt : File} {node : Fdt.Node}

theorem statusProp {s : Fdt.Field} (st : node.get "status" = some s)
    (len : (s.len == 5) = true) (code : encoded dt (Census.position node) = true) :
    Fdt.stringProp dt node "status" = some (label (on dt (Census.position node))) := by
  have eq := beq_iff_eq.mp code
  simp only [Census.position,st,Option.getD_some] at eq ⊢
  rw [Fdt.stringProp,st,Option.map_some,beq_iff_eq.mp len]
  cases bit : on dt s.off <;> rw [bit] at eq
  · exact congrArg some (Fdt.propertyText_cstr (s := label false) eq)
  exact congrArg some (Fdt.propertyText_cstr (s := label true) eq)

theorem id_eq (a : Agreement (scanMask src) src dt) (valid : binding src node = true)
    (named : node.named "cpu" = true) (code : encoded dt (Census.position node) = true) :
    Fdt.hartId dt node = if on dt (Census.position node)
      then some ((Fdt.regId dt node).getD 0) else none := by
  simp only [binding,named,Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_eq_true,
    beq_iff_eq,bne_iff_ne,Option.isSome_iff_exists] at valid
  obtain ⟨⟨⟨⟨⟨⟨status,reg⟩,mm⟩,ty⟩,⟨mmu,hmm⟩⟩,ne⟩,hty⟩ := valid
  rw [hmm,ne_eq,Option.some.injEq] at ne
  obtain ⟨s,st,len⟩ := (Option.any_eq_true _ _).mp status
  obtain ⟨r,rp,width⟩ := (Option.any_eq_true _ _).mp reg
  have read := (register_layout a width).read rp
  have seen := statusProp st len code
  simp [Fdt.ascii] at ne
  cases bit : on dt (Census.position node) <;> rw [bit] at seen <;>
    simp [Fdt.hartId,Fdt.usableHart,bind,Option.bind,failure,named,st,seen,label,guard,Fdt.ascii,a.stringProp mm,a.stringProp ty,hmm,
      ne,hty,read]

theorem collect (a : Agreement (scanMask src) src dt) (nodes : List Fdt.Node)
    (valid : nodes.all (binding src) = true)
    (codes : ∀ n ∈ nodes, n.named "cpu" = true → encoded dt (Census.position n) = true) :
    nodes.filterMap (Fdt.hartId dt) = Census.ids dt (on dt) nodes := by
  unfold Census.ids
  induction nodes with
  | nil => rfl
  | cons n ns ih =>
    rw [List.all_cons,Bool.and_eq_true] at valid
    have tail := ih valid.2 (fun x hx => codes x (.tail _ hx))
    rw [List.filterMap_cons,tail,List.filter_cons]
    cases named : n.named "cpu" with
    | false =>
      have bad : Fdt.hartId dt n = none := Fdt.hartId_nonCpu _ named
      rw [bad]
      rfl
    | true =>
      rw [id_eq a valid.1 named (codes n (.head _) named)]
      simp only [ite_true,List.filter_cons]
      cases on dt (Census.position n) <;> rfl

theorem decoded (parser : parserClear (scanMask src) src = true)
    (valid : inventory src = true) (ok : compatible src dt = true)
    {r : Resources} (read : Runtime.discover dt = some r) :
    r.ids.length = count dt := by
  obtain ⟨agree,fields⟩ := Bool.and_eq_true_iff.mp ok
  have a := Agreement.check agree
  unfold inventory at valid
  obtain ⟨t,tree,checks⟩ := (Option.any_eq_true _ _).mp valid
  obtain ⟨nodes,pos⟩ := Bool.and_eq_true_iff.mp checks
  have same := (beq_iff_eq.mp pos).trans (offsets_eq a parser).symm
  have ids := collect a _ nodes (by
    intro n hn cpu
    apply List.all_eq_true.mp fields
    rw [← same]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hn,cpu⟩))
  rw [Runtime.discover,a.parse parser,tree,Option.bind_some,Fdt.resources] at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  simp only [ids,Census.ids,List.length_map,count,← same]
  generalize t.children.filter (·.named "cpu") = cpus
  induction cpus with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.filter_cons]
    split <;> simp [ih]

end M0.Runtime.Reloc.Family.Raw
