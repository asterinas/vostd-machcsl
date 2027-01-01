import M0.DeviceTree.Format.ProjectChildren

/-! Relate the direct /cpus and /memory queries and its two iterators to the fields
and direct children used by M0's existing resource projection. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

namespace Library

variable {s : Scope} {xs ts : List Token} {target : Name} {v : Visit} {g : Gap}
  {doc : Document} {fill : Fill} {leading : Bool} {r : Report} {o : Outcome}

variable {name key : Name} {field : Field} {nodes : List Node} {bad : Option Gap}
  {inner rest : List Token}

variable {node root parent : Node} {acc nextState : PartialTree} {tree : Tree}
  {after : List Token} {ancestors : List Node}

inductive Binding where
  | cpu
  | memory

namespace Binding

def component : Binding → String
  | .cpu => "cpus"
  | .memory => "memory"

def get : Binding → Tree → Node
  | .cpu => Tree.cpus
  | .memory => Tree.memory

def pending : Binding → PartialTree → Option Node
  | .cpu => PartialTree.cpus
  | .memory => PartialTree.memory

def extras : Binding → List Node → List Node
  | .cpu => id
  | .memory => fun _ => []

def recorded (b : Binding) (acc : PartialTree) := b.extras acc.children.reverse

variable {b : Binding}

private theorem named (name : Name) (b : Binding) :
    matchesName (ascii b.component) name = (Node.mk name []).named b.component := by
  cases b <;> rfl

private theorem unique (memory : node.named "memory" = true) :
    ¬node.named "cpus" = true := by
  intro cpu
  simp only [Node.named,beq_iff_eq] at cpu memory
  exact absurd (cpu.symm.trans memory) (by decide)

private theorem captured (h : Fdt.close (capture acc node nodes) (finish node xs) [root] =
    some nextState) (nameOk : node.named b.component = true) :
    (b.pending acc).isNone = true ∧ b.pending nextState = some (finish node xs) ∧
      b.recorded nextState = b.recorded acc ++ b.extras nodes := by
  have key : (finish node xs).named b.component = true := nameOk
  cases b with
  | cpu =>
    simp only [component] at nameOk key
    simp only [Fdt.close,key,ite_true,capture,nameOk] at h
    obtain ⟨_,guarded,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    unfold guard at guarded
    split at guarded
    · refine ⟨by assumption,rfl,?_⟩
      simp [recorded,extras]
    cases guarded
  | memory =>
    simp only [component] at nameOk key
    simp only [Fdt.close,key,ite_true,ite_eq_right (unique key),capture,
      ite_eq_right (unique nameOk)] at h
    obtain ⟨_,guarded,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    unfold guard at guarded
    split at guarded
    · exact ⟨by assumption,rfl,rfl⟩
    cases guarded

private theorem close_other (h : Fdt.close (capture acc node nodes) (finish node xs) [root] =
    some nextState) (other : ¬node.named b.component = true) :
    b.pending nextState = b.pending acc ∧ b.recorded nextState = b.recorded acc := by
  have key : ¬(finish node xs).named b.component = true := other
  cases b with
  | cpu =>
    simp only [component] at other key
    simp only [Fdt.close,ite_eq_right key,capture,ite_eq_right other] at h
    split at h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨rfl,rfl⟩
    cases h
    exact ⟨rfl,rfl⟩
  | memory =>
    simp only [component] at other key
    simp only [Fdt.close,ite_eq_right key] at h
    have keep : (capture acc node nodes).memory = acc.memory := by
      unfold capture; split <;> rfl
    split at h
    · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      exact ⟨keep,rfl⟩
    cases h
    exact ⟨keep,rfl⟩

/-- Closing a matching resource node fixes the projection slot. A later
sibling cannot replace it on a successful walk. -/
private theorem settled (body : Body s xs) (present : b.pending acc = some parent)
    (ok : project xs [root] acc = some tree) :
    b.get tree = parent ∧ b.extras tree.children = b.recorded acc := by
  induction body generalizing root acc with
  | close =>
    obtain ⟨out,closed,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,closed⟩ := Option.bind_eq_some_iff.mp closed
    cases closed
    obtain ⟨_,cpu,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,mem,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    cases b with
    | cpu => exact ⟨Option.some.inj (cpu.symm.trans present),rfl⟩
    | memory => exact ⟨Option.some.inj (mem.symm.trans present),rfl⟩
  | nop _ ih => exact ih present ok
  | property _ _ ih =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact ih present ok
  | @child _ pos name inner tail _ inside _ _ ih =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,inventory⟩ := inventory inside
    obtain ⟨out,closed,more⟩ := inventory.projected ok
    by_cases same : (Node.mk name []).named b.component = true
    · have absent := (captured (b := b) closed same).1
      rw [present] at absent
      cases absent
    obtain ⟨cpu,children⟩ := close_other (b := b) closed same
    rw [←children]
    exact ih (cpu.trans present) more

def Details (b : Binding) (doc : Document) (j : Nat) (tree : Tree) : Prop :=
  ∃ fields bad nodes, Inventory fields nodes bad ∧ b.extras tree.children = b.extras nodes ∧
    viewAt doc j = some (b.get tree,answer nodes (interruption .initial fields) bad) ∧
    Body {} fields ∧ ∃ front name rest,
      doc.tokens = front ++ (⟨j,.enter name⟩ :: (fields ++ rest))

private theorem seek_node (valid : Valid dt doc fill) (body : Body s xs)
    (part : ∃ front, doc.tokens = front ++ xs)
    (noneYet : b.recorded acc = []) (ok : project xs [root] acc = some tree)
    (found : (seek doc.hdr (ascii b.component) n leading xs).outcome = .found j) :
    Details b doc j tree := by
  induction body generalizing n leading root acc with
  | close => cases n <;> cases found
  | @nop _ pos tail _ ih =>
    obtain ⟨front,eq⟩ := part
    have sub : ∃ before, doc.tokens = before ++ tail := ⟨front ++ [⟨pos,.nop⟩],by simp [eq]⟩
    cases n with
    | zero => cases found
    | succ n =>
      cases leading with
      | true => exact ih (n:=n) (leading:=true) sub noneYet ok found
      | false =>
        rw [seek] at found
        split at found
        · cases found
        exact ih (n:=n) (leading:=false) sub noneYet ok found
  | @property _ pos key field tail _ _ ih =>
    obtain ⟨front,eq⟩ := part
    have sub : ∃ before, doc.tokens = before ++ tail :=
      ⟨front ++ [⟨pos,.property key field⟩],by simp [eq]⟩
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases n with
    | zero => cases found
    | succ n => exact ih (n:=n) (leading:=false) sub noneYet ok found
  | @child _ pos name inner tail _ child rest _ ih =>
    obtain ⟨front,eq⟩ := part
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨nodes,bad,inv⟩ := inventory child
    obtain ⟨out,closed,more⟩ := inv.projected ok
    cases n with
    | zero => cases found
    | succ n =>
      rw [seek_child child,named] at found
      split at found
      · rename_i same
        cases found
        obtain ⟨_,cpu,children⟩ := captured (b := b) closed same
        obtain ⟨key,actual⟩ := settled rest cpu more
        rw [children,noneYet,List.nil_append] at actual
        rw [finish_empty] at key
        have bytes := valid.bytes
        rw [eq] at bytes
        refine ⟨inner,bad,nodes,inv,actual,?_,child,front,name,tail,eq⟩
        rw [viewAt,eq,bytes.drop.1]
        change some (enter name (inner ++ tail),
          collect (inner ++ tail).length .initial (inner ++ tail)) = _
        have label : enter name (inner++tail) = enter name inner := by
          rw [enter,properties_append child];rfl
        rw [label,key,inv.result .initial (by simp)]
      rename_i other
      obtain ⟨_,children⟩ := close_other (b := b) closed other
      cases gap : firstGap inner with
      | some => rw [gap] at found;cases found
      | none =>
        rw [gap] at found
        have sub : ∃ before, doc.tokens = before ++ tail :=
          ⟨front ++ (⟨pos,.enter name⟩ :: inner),by simp [eq]⟩
        exact ih (n:=n) (leading:=false) sub (children.trans noneYet) more found

theorem details (b : Binding) (valid : Valid dt doc fill) (parsed : Fdt.parse dt = some tree)
    (found : (direct doc.hdr (ascii b.component) doc.tokens).outcome = .found j) :
    Details b doc j tree := by
  rw [valid.parse] at parsed
  have go (xs : List Token) (syntaxOk : Root xs) (part : ∃ front, doc.tokens = front ++ xs)
      (ok : project xs [] {} = some tree)
      (found : (direct doc.hdr (ascii b.component) xs).outcome = .found j) : Details b doc j tree := by
    induction syntaxOk with
    | @nop pos tail _ ih =>
      obtain ⟨front,eq⟩ := part
      exact ih ⟨front ++ [⟨pos,.nop⟩],by simp [eq]⟩ ok found
    | @start pos tail body =>
      obtain ⟨front,eq⟩ := part
      exact seek_node (acc := {}) (root := ⟨[],[]⟩) (n:=tail.length) (leading:=true) valid body
        ⟨front ++ [⟨pos,.enter []⟩],by simp [eq]⟩ (by cases b <;> rfl) ok found
  exact go _ valid.syntaxOk ⟨[],rfl⟩ parsed found

end Binding

end Library

end M0.Runtime.Fdt.Format
