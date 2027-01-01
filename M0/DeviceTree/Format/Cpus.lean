import M0.DeviceTree.Format.Binding

/-! Reconstruct the exact input of the resource projection from the root
property iterator, the memory node lookup, and the CPU child iterator.
The predicates refer only to the direct component searches. -/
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

/-- Specialize the common binding theorem to obtain both the CPU
parent and all its direct children in their original order. -/
theorem details (valid : Valid dt doc fill) (parsed : Fdt.parse dt = some tree)
    (found : (direct doc.hdr (ascii "cpus") doc.tokens).outcome = .found j) :
    ∃ fields bad, Inventory fields tree.children bad ∧
      viewAt doc j = some (tree.cpus,answer tree.children (interruption .initial fields) bad) ∧
      Body {} fields ∧ ∃ front name rest,
        doc.tokens = front ++ (⟨j,.enter name⟩ :: (fields ++ rest)) := by
  obtain ⟨fields,bad,nodes,inv,eq,view,rest⟩ := Binding.details .cpu valid parsed found
  change tree.children = nodes at eq
  subst nodes
  exact ⟨fields,bad,inv,view,rest⟩

/-- Completion gives exactly the CPU parent and direct children used
by the resource decoder. A query may still fail before this point. -/
theorem cpus_agree {parent : Node} (valid : Valid dt doc fill)
    (parsed : Fdt.parse dt = some tree)
    (done : inspect doc "cpus" = some (parent,.complete nodes)) :
    parent = tree.cpus ∧ nodes = tree.children := by
  unfold inspect at done
  split at done <;> try cases done
  rename_i pos found
  obtain ⟨fields,bad,_,eq,_⟩ := details valid parsed found
  rw [eq] at done
  cases h : interruption .initial fields <;> cases bad <;> simp [answer,h] at done
  exact ⟨done.1.symm,done.2.symm⟩


/-- Only the parent fields are needed from /memory. Project away
the independently modeled child iterator, including its stop reason. -/
def memoryNode (doc : Document) : Option Node := (inspect doc "memory").map Prod.fst

theorem memory_agree (valid : Valid dt doc fill) (parsed : Fdt.parse dt = some tree)
    (found : (direct doc.hdr (ascii "memory") doc.tokens).outcome = .found j) :
    memoryNode doc = some tree.memory := by
  obtain ⟨_,_,_,_,_,view,_⟩ := Binding.details .memory valid parsed found
  rw [memoryNode,inspect,found]
  exact congrArg (Option.map Prod.fst) view

def views (doc : Document) : Option Tree := do
  let root ← rootNode doc.tokens
  let memory ← memoryNode doc
  let (cpus,.complete children) ← inspect doc "cpus" | none
  return ⟨root,cpus,memory,children⟩

/-- An independent success of the projection is required. The direct
search is first-match, while the projection can reject duplicate stems. -/
theorem views_agree {actual : Tree} (valid : Valid dt doc fill)
    (parsed : Fdt.parse dt = some tree) (ok : views doc = some actual) : actual = tree := by
  have parent := root_agree valid parsed
  have found : ∃ j, (direct doc.hdr (ascii "memory") doc.tokens).outcome = .found j := by
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp ok
    unfold memoryNode inspect at h
    split at h <;> try cases h
    exact ⟨_,by assumption⟩
  obtain ⟨_,matchMem⟩ := found
  have mem := memory_agree valid parsed matchMem
  simp only [views,parent,mem,bind,Option.bind_some] at ok
  obtain ⟨⟨cpu,batch⟩,inspected,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases batch <;> try cases ok
  obtain ⟨rfl,rfl⟩ := cpus_agree valid parsed inspected
  rfl

theorem resources_agree {actual : Tree} (valid : Valid dt doc fill)
    (parsed : Fdt.parse dt = some tree) (ok : views doc = some actual) :
    resources dt actual = Runtime.discover dt := by
  rw [views_agree valid parsed ok,Runtime.discover,parsed,Option.bind_some]

end Library

end M0.Runtime.Fdt.Format
