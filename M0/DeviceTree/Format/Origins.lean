import M0.DeviceTree.Format.Cover

/-! All fields selected by the resource projection have an actual
property token in the same document. This includes disabled CPUs and
all direct children of /cpus. -/
namespace M0.Runtime.Fdt.Format
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries
open SkipTail (Word Tail)
open SkipReturn (Label Forest)
open SkipEnter.Properties (Items)
open Library (firstGap)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

variable {dt : File} {hdr : Header} {mask : Mask} {j k i n : Nat}
  {key : Name} {s : Scope} {ts xs suffix : List Token}

variable {doc : Document} {fill : Fill} {f : Field} {p : Hole} {t : Token}

def Sourced (ts : List Token) (node : Node) : Prop :=
  ∀ (key : String) (f : Field), node.get key = some f → Origin ts f

structure Sources (ts : List Token) (tree : Tree) : Prop where
  root : Sourced ts tree.root
  cpus : Sourced ts tree.cpus
  memory : Sourced ts tree.memory
  children : ∀ node ∈ tree.children, Sourced ts node

private structure Pending (ts : List Token) (acc : PartialTree) : Prop where
  root : ∀ node, acc.root = some node → Sourced ts node
  cpus : ∀ node, acc.cpus = some node → Sourced ts node
  memory : ∀ node, acc.memory = some node → Sourced ts node
  children : ∀ node ∈ acc.children, Sourced ts node

variable {tree : Tree} {acc acc' : PartialTree} {node : Node} {stack : List Node}

private theorem Pending.close (h : Pending ts acc) (cur : Sourced ts node)
    (ok : Fdt.close acc node stack = some acc') : Pending ts acc' := by
  have useNew : ∀ n, some node = some n → Sourced ts n := by
    intro n eq
    cases eq
    exact cur
  unfold Fdt.close at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    exact ⟨useNew,h.cpus,h.memory,h.children⟩
  · split at ok
    · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      exact ⟨h.root,useNew,h.memory,h.children⟩
    split at ok
    · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      exact ⟨h.root,h.cpus,useNew,h.children⟩
    cases ok
    exact h
  · split at ok
    · cases ok
      refine ⟨h.root,h.cpus,h.memory,?_⟩
      intro n mem
      rcases List.mem_cons.mp mem with rfl|old
      · exact cur
      exact h.children _ old
    cases ok
    exact h
  cases ok
  exact h

private theorem project_sources (hit : project ts stack acc = some tree)
    (sub : ts ⊆ xs) (hs : ∀ n ∈ stack, Sourced xs n) (ht : Pending xs acc) :
    Sources xs tree := by
  induction ts generalizing stack acc with
  | nil =>
    rw [project] at hit
    obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,root,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,cpus,hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_,mem,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    exact ⟨ht.root _ root,ht.cpus _ cpus,ht.memory _ mem,fun n m =>
      ht.children n (List.mem_reverse.mp m)⟩
  | cons tok tail ih =>
    obtain ⟨pos,sym⟩ := tok
    have rest : tail ⊆ xs := fun {_} m => sub (List.mem_cons_of_mem _ m)
    cases sym with
    | enter name =>
      obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
      apply ih hit rest _ ht
      intro n hn
      rcases List.mem_cons.mp hn with rfl | old
      · intro _ _ prop
        cases prop
      exact hs n old
    | nop => exact ih hit rest hs ht
    | leave =>
      cases stack with
      | nil => cases hit
      | cons n ns =>
        obtain ⟨_,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
        exact ih hit rest (fun _ hn => hs _ (List.mem_cons_of_mem _ hn))
          (ht.close (hs n List.mem_cons_self) ok)
    | property key value =>
      cases stack with
      | nil => cases hit
      | cons n ns =>
        obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
        apply ih hit rest _ ht
        intro m hm
        rcases List.mem_cons.mp hm with rfl | old
        · intro k p prop
          simp only [Node.get,List.lookup] at prop
          split at prop
          · cases prop
            exact ⟨pos,key,sub List.mem_cons_self⟩
          exact hs n List.mem_cons_self k p prop
        exact hs _ (List.mem_cons_of_mem _ old)

theorem Valid.sources (v : Valid dt doc fill) (h : Fdt.parse dt = some tree) :
    Sources doc.tokens tree := by
  rw [v.parse] at h
  exact project_sources h (fun _ m => m) (by simp)
    ⟨by simp,by simp,by simp,by simp⟩

end M0.Runtime.Fdt.Format
