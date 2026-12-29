import M0.Certificates.Family.Statuses

/-! Relate arbitrary status choices to the independent resource decoder.
The census reads the reg cells from the base file. Its length depends
on the choices, even when the node count is left symbolic. -/

namespace M0.Runtime.Reloc.Feature
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Rust.PostFdt

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

open Family

namespace Census

def clear (rs : List Round) (pos n : Nat) : Bool :=
  rs.all fun r => pos+n ≤ r.pos || r.pos+5 ≤ pos

def outside (rs : List Round) (node : Fdt.Node) (key : String) : Bool :=
  (node.get key).any fun p => clear rs p.off p.len

def position (node : Fdt.Node) := ((node.get "status").getD default).off

def entry (src base : File) (rs : List Round) (node : Fdt.Node) : Bool :=
  if !node.named "cpu" then true else
    match node.get "status" with
    | none => false
    | some p =>
      p.len == 5 && outside rs node "mmu-type" && outside rs node "device_type" &&
      outside rs node "reg" && (Fdt.stringProp base node "mmu-type").isSome &&
      Fdt.stringProp base node "mmu-type" != some (Fdt.ascii "riscv,none") &&
      Fdt.stringProp base node "device_type" == some (Fdt.ascii "cpu") &&
      (Fdt.regId base node).isSome &&
      Fdt.cstr (paint src p.off true) p.off 5 == some (Fdt.ascii "okay") &&
      Fdt.cstr (paint src p.off false) p.off 5 == some (Fdt.ascii "fail")

def layout (src base : File) (rs : List Round) (tree : Fdt.Tree) : Bool :=
  outside rs tree.cpus "#address-cells" && outside rs tree.cpus "#size-cells" &&
  outside rs tree.memory "reg" &&
  tree.children.all (entry src base rs) &&
  (tree.children.filter (·.named "cpu")).map position == rs.map Round.pos

def ids (base : File) (on : Nat → Bool) (nodes : List Fdt.Node) :=
  ((nodes.filter (·.named "cpu")).filter (fun n => on (position n))).map fun n =>
    (Fdt.regId base n).getD 0

variable {src base : File} {rs : List Round} {node : Fdt.Node} {key : String}
    (on : Nat → Bool)

theorem bytes {pos n j : Nat} (ok : clear rs pos n = true) (hj : j < n) :
    (assign on base rs).byte (pos+j) = base.byte (pos+j) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [clear,List.all_cons,Bool.and_eq_true] at ok
    have head := Bool.or_eq_true_iff.mp ok.1
    simp only [decide_eq_true_eq] at head
    rw [assign,paint,StatusWidth.size,Edit.outside _ _ _ _ _ (by omega)]
    exact ih ok.2

theorem stringEq {d e : File} {pos n : Nat}
    (h : ∀ j < n, d.byte (pos+j) = e.byte (pos+j)) :
    Fdt.cstr d pos n = Fdt.cstr e pos n := by
  induction n generalizing pos with
  | zero => rfl
  | succ n ih =>
    have first := h 0 (Nat.zero_lt_succ _)
    rw [Nat.add_zero] at first
    have rest := ih (pos := pos+1) (fun j hj => by
      rw [Nat.add_assoc]
      exact h (1+j) (by omega))
    rw [Fdt.cstr,Fdt.cstr,first,rest]

theorem string (ok : outside rs node key = true) :
    Fdt.stringProp (assign on base rs) node key = Fdt.stringProp base node key := by
  rw [Fdt.stringProp,Fdt.stringProp]
  unfold outside at ok
  cases q : node.get key with
  | none => rfl
  | some p =>
    rw [q,Option.any_some] at ok
    simp only [Option.map_some]
    exact congrArg some (Fdt.propertyText_eq (fun _ hj => bytes on ok hj))

theorem cell (ok : outside rs node key = true) :
    Fdt.cell (assign on base rs) node key = Fdt.cell base node key := by
  rw [Fdt.cell,Fdt.cell]
  unfold outside at ok
  cases q : node.get key with
  | none => rfl
  | some p =>
    rw [q,Option.any_some] at ok
    by_cases w : p.len = 4
    · rw [w] at ok
      have eq : Fdt.word (assign on base rs) p.off = Fdt.word base p.off :=
        Edit.be_eq (fun _ hj => bytes on ok hj)
      simp only [bind,Option.bind,eq]
    simp [guard,w]
    rfl

theorem regId (ok : outside rs node "reg" = true) :
    Fdt.regId (assign on base rs) node = Fdt.regId base node := by
  obtain ⟨p,field,safe⟩ := (Option.any_eq_true _ _).mp ok
  have eq : Fdt.be (assign on base rs) p.off p.len = Fdt.be base p.off p.len :=
    Edit.be_eq (fun _ hj => bytes on safe hj)
  simp only [Fdt.regId,field,bind,Option.bind,eq]

theorem cpu (ok : entry src base rs node = true) (named : node.named "cpu" = true)
    (read : hit src (assign on base rs) (position node) (on (position node)) = true) :
    Fdt.hartId (assign on base rs) node =
      if on (position node) then some ((Fdt.regId base node).getD 0) else none := by
  simp only [entry,named,Bool.not_true,Bool.false_eq_true,ite_false] at ok
  cases st : node.get "status" with
  | none => simp [st] at ok
  | some p =>
    rw [st] at ok
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Option.isSome_iff_exists] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨width,mm⟩,ty⟩,reg⟩,⟨mmu,hmm⟩⟩,ne⟩,hty⟩,⟨id,hid⟩⟩,yes⟩,no⟩ := ok
    rw [hmm,ne_eq,Option.some.injEq] at ne
    simp only [position,st,Option.getD_some] at read ⊢
    simp only [hit,List.all_eq_true,List.mem_range,beq_iff_eq] at read
    have same := Fdt.propertyText_eq read
    have status : Fdt.stringProp (assign on base rs) node "status" =
        some (Fdt.propertyText (paint src p.off (on p.off)) p.off 5) := by
      rw [Fdt.stringProp,st,Option.map_some,width,same]
    cases bit : on p.off
    · rw [bit,show Fdt.propertyText _ _ 5 = Fdt.ascii "fail" from
        Fdt.propertyText_cstr (s := Fdt.ascii "fail") no] at status
      simp [Fdt.hartId,Fdt.usableHart,bind,Option.bind,failure,named,st,status,guard,Fdt.ascii]
    · rw [bit,show Fdt.propertyText _ _ 5 = Fdt.ascii "okay" from
        Fdt.propertyText_cstr (s := Fdt.ascii "okay") yes] at status
      have readId := (regId on reg).trans hid
      simp [Fdt.hartId,Fdt.usableHart,bind,Option.bind,failure,named,st,status,guard,string on mm,string on ty,readId,
        hmm,ne,hty,hid]

theorem collect (a : Agreement (scanMask src) src base)
    (hs : Edit.packed src) (hp : Edit.packed base) (bounds : Slots src rs)
    (nodes : List Fdt.Node) (entries : nodes.all (entry src base rs) = true)
    (slots : ∀ n ∈ nodes, n.named "cpu" = true → ∃ r ∈ rs, r.pos = position n) :
    nodes.filterMap (Fdt.hartId (assign on base rs)) = ids base on nodes := by
  unfold ids
  induction nodes with
  | nil => rfl
  | cons n ns ih =>
    rw [List.all_cons,Bool.and_eq_true] at entries
    have tail := ih entries.2 (fun x hx => slots x (.tail _ hx))
    rw [List.filterMap_cons,tail,List.filter_cons]
    cases named : n.named "cpu" with
    | false =>
      have bad : Fdt.hartId (assign on base rs) n = none := by
        exact Fdt.hartId_nonCpu _ named
      rw [bad]
      rfl
    | true =>
      obtain ⟨r,hr,eq⟩ := slots n (.head _) named
      have hit := readback on a hs hp bounds r hr
      rw [eq] at hit
      rw [cpu on entries.1 named hit]
      simp only [ite_true,List.filter_cons]
      cases on (position n) <;> rfl

private theorem cpuLayout (xs : List Fdt.Node) (checks : xs.all (entry src base rs) = true)
    (cells : Option Nat) :
    Fdt.cpuCells (assign on base rs) xs cells = Fdt.cpuCells base xs cells := by
  apply sameCpuCells
  intro node hn named
  have ok := List.all_eq_true.mp checks node hn
  simp only [entry,named,Bool.not_true,Bool.false_eq_true,ite_false] at ok
  cases st : node.get "status" with
  | none => simp [st] at ok
  | some p =>
    rw [st] at ok
    simp only [Bool.and_eq_true,Option.isSome_iff_exists] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨_,reg⟩,_⟩,_⟩,_⟩,⟨id,hid⟩⟩,_⟩,_⟩ := ok
    exact regId on reg

theorem discover (a : Agreement (scanMask src) src base)
    (hs : Edit.packed src) (hp : Edit.packed base) (bounds : Slots src rs)
    (parser : parserClear (scanMask src) src = true)
    {tree : Fdt.Tree} (parsed : Fdt.parse src = some tree)
    (ok : layout src base rs tree = true)
    {old : Resources} (prior : Runtime.discover base = some old) :
    Runtime.discover (assign on base rs) = some ⟨old.ram,ids base on tree.children⟩ ∧
      (ids base on tree.children).length = ((rs.map Round.pos).filter on).length := by
  simp only [layout,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨ca,cz⟩,ram⟩,nodes⟩,positions⟩ := ok
  refine ⟨?_,?_⟩
  · have fields := collect on a hs hp bounds tree.children nodes (by
      intro n hn named
      have mem : position n ∈ rs.map Round.pos := by
        rw [← positions]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hn,named⟩)
      exact List.mem_map.mp mem)
    rw [Runtime.discover,a.parse parser,parsed,Option.bind_some] at prior
    rw [Runtime.discover,(unchanged on a bounds).parse parser,parsed,Option.bind_some,Fdt.resources,
      (unchanged on a bounds).widths parser parsed,← a.widths parser parsed,
      cell on ca,cell on cz,fields,cpuLayout on _ nodes]
    obtain ⟨u,root,prior⟩ := Option.bind_eq_some_iff.mp prior
    obtain ⟨v,cpus,prior⟩ := Option.bind_eq_some_iff.mp prior
    obtain ⟨mem,field,prior⟩ := Option.bind_eq_some_iff.mp prior
    obtain ⟨w,len,prior⟩ := Option.bind_eq_some_iff.mp prior
    rw [outside,field,Option.any_some] at ram
    have width : mem.len = u.length := by
      apply Classical.byContradiction
      intro bad
      simp [guard,bad] at len
    rw [width] at ram
    obtain ⟨first,last⟩ := sameBankBytes (src := base) (dt := assign on base rs)
      (pos := mem.off) u (fun _ hj => bytes on ram hj)
    cases prior
    exact Option.bind_eq_some_iff.mpr ⟨u,root,Option.bind_eq_some_iff.mpr
      ⟨v,cpus,Option.bind_eq_some_iff.mpr ⟨mem,field,Option.bind_eq_some_iff.mpr
        ⟨w,len,by rw [first,last]; rfl⟩⟩⟩⟩
  · rw [ids,List.length_map,← positions]
    generalize tree.children.filter (·.named "cpu") = cpus
    induction cpus with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,List.filter_cons]
      split <;> simp [ih]

end Census
end M0.Runtime.Reloc.Feature
