import M0.Certificates.Family.FromFile

/-! Relate the three searches, the processor iterator and the independent
decoder for arbitrary lists of nodes. No template or execution proof is
needed for these identities. -/
namespace M0.Runtime.Reloc.Family.FromFile
open MachCSL Queries

set_option maxHeartbeats 3200000

theorem children_count (dt : File) (pos : Nat) (nodes : List Fdt.Node) :
    ((children dt pos nodes).map (fun x => x.kind.delta)).sum =
      (nodes.filterMap (Fdt.hartId dt)).length := by
  induction nodes generalizing pos with
  | nil => rfl
  | cons node nodes ih =>
    rw [children,List.filterMap_cons]
    dsimp only
    split
    · simp only [List.map_cons,List.sum_cons,ih]
      cases Fdt.hartId dt node <;> simp [Child.Kind.delta,Nat.add_comm]
    · rename_i no
      have skip : Fdt.hartId dt node = none := Fdt.hartId_nonCpu dt (Bool.eq_false_iff.mpr no)
      simp only [List.map_cons,List.sum_cons,ih,skip]
      rw [Child.Kind.delta,Nat.zero_add]

/-- Some usable CPU nodes contribute to the ISA intersection but lack
a countable descriptor. The converse cannot occur. This inequality
concerns the input filters, independently of the selected scan cache. -/
theorem count_le_usable (dt : File) (pos : Nat) (nodes : List Fdt.Node) :
    ((children dt pos nodes).map (fun x => x.kind.delta)).sum ≤
      (nodes.filter fun n => (Fdt.usableHart dt n).isSome).length := by
  rw [children_count]
  induction nodes with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    rw [List.filterMap_cons,List.filter_cons]
    cases read : Fdt.hartId dt n with
    | none =>
      cases on : (Fdt.usableHart dt n).isSome
      · exact ih
      exact Nat.le_succ_of_le ih
    | some id =>
      simp only [Fdt.usable_of_id read,Option.isSome_some,ite_true,List.length_cons]
      exact Nat.succ_le_succ ih

/-- The generated schedule counts enabled processors exactly once.
There is no assumption on the number, order or kind of the other nodes. -/
theorem harts_eq {dt : File} {r : Resources} (read : Runtime.discover dt = some r) :
    harts dt = r.ids.length := by
  obtain ⟨t,tree,read⟩ := Option.bind_eq_some_iff.mp read
  unfold Fdt.resources at read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  simp only [harts,route,tree,Option.map_some,Option.getD_some,children_count]

private theorem split_children (dt : File) (pos : Nat) (nodes : List Fdt.Node)
    (forms : List Pattern.Form) (top : Fdt.Node)
    (cpus : ∀ x ∈ nodes, x.named "cpu" = true)
    (widths : nodes.mapM (fun x => Pattern.Form.ofLength x.name.length) = some forms) :
    ∃ xs : List Child.Item,
      xs.length = nodes.length ∧ xs.length = forms.length ∧
      children dt pos (nodes ++ [top]) =
        xs ++ children dt (forms.foldl (fun i _ => nextChild dt i) pos) [top] := by
  induction nodes generalizing pos forms with
  | nil =>
    simp at widths
    subst forms
    exact ⟨[],rfl,rfl,rfl⟩
  | cons x nodes ih =>
    rw [List.mapM_cons] at widths
    obtain ⟨form,_,widths⟩ := Option.bind_eq_some_iff.mp widths
    obtain ⟨rest,more,widths⟩ := Option.bind_eq_some_iff.mp widths
    cases widths
    obtain ⟨xs,len,formLen,suffix⟩ := ih (nextChild dt pos) rest
      (fun y hy => cpus y (.tail _ hy)) more
    rw [List.cons_append,children]
    simp only [cpus x (.head _),ite_true,suffix,List.foldl_cons]
    exact ⟨_ :: xs,congrArg Nat.succ len,congrArg Nat.succ formLen,rfl⟩

/-- Every search starts its core walk at the same cursor as the child
iterator. Their traversal lengths refer to the same list of cores. -/
theorem topology_eq {dt : File} {tree : Fdt.Tree} {nodes : List Fdt.Node}
    {top : Fdt.Node} {x : Names}
    (parsed : Fdt.parse dt = some tree) (shape : tree.children = nodes ++ [top])
    (cpus : ∀ n ∈ nodes, n.named "cpu" = true) (last : top.named "cpu" = false)
    (plan : names dt = some x) :
    ∃ (items : List Child.Item) (s : Child.Step),
      (route dt).children.items = items ++ [⟨s,.topology⟩] ∧
      items.length = nodes.length ∧ items.length = x.cpus.length ∧
      s.pos = x.cpus.foldl (fun i _ => nextChild dt i) (firstChild dt) ∧
      s.stop = s.pos + 36 + 32 * x.cores.length ∧
      s.blocks = Pattern.Topology.total true x.cores := by
  have filtered : tree.children.filter (·.named "cpu") = nodes := by
    rw [shape,List.filter_append,List.filter_eq_self.mpr cpus]
    simp [last]
  unfold names at plan
  rw [parsed] at plan
  obtain ⟨_,p,plan⟩ := Option.bind_eq_some_iff.mp plan
  cases p
  simp only [filtered] at plan
  obtain ⟨forms,widths,plan⟩ := Option.bind_eq_some_iff.mp plan
  obtain ⟨_,_,plan⟩ := Option.bind_eq_some_iff.mp plan
  cases plan
  obtain ⟨xs,n,f,rest⟩ := split_children dt (firstChild dt) nodes forms top cpus widths
  let pos := forms.foldl (fun i _ => nextChild dt i) (firstChild dt)
  let s := Pattern.Topology.candidate dt ⟨parent dt,pos,0,top.name.length,0⟩
  refine ⟨xs,s,?_,n,f,rfl,rfl,rfl⟩
  simp only [route,parsed,Option.map_some,Option.getD_some,shape,rest]
  rw [children]
  simp only [last,Bool.false_eq_true,ite_false,children]
  rfl

end M0.Runtime.Reloc.Family.FromFile
