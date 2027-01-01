import M0.DeviceTree.Format.Bounds

/-! A projection of the decoded events to M0's boot resources. Structural
validity does not require /cpus or /memory. Projection is allowed to fail
independently, exactly as in the original byte-based Fdt.walk. -/
namespace M0.Runtime.Fdt.Format
open MachCSL

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {dt : File} {hdr : Header} {j k n : Nat}

def project : List Token → List Node → PartialTree → Option Tree
  | [],stack,t => do
    guard stack.isEmpty
    return ⟨← t.root, ← t.cpus, ← t.memory, t.children.reverse⟩
  | tok::ts,stack,t => do
    match tok.symbol with
    | .enter name =>
      guard t.root.isNone
      project ts (⟨name,[]⟩ :: stack) t
    | .leave =>
      let node :: rest := stack | none
      project ts rest (← close t node rest)
    | .property key value =>
      let node :: rest := stack | none
      guard (node.props.lookup key).isNone
      project ts ({node with props := (key,value) :: node.props} :: rest) t
    | .nop => project ts stack t

/-- The equivalence also covers projection failure. The old consumer
can stop early or reject a shape independently of lexical correctness. -/
theorem TokenStream.walk_eq {ts : List Token} (s : TokenStream dt hdr j ts)
    (room : ts.length < n) (stack : List Node) (t : PartialTree) :
    walk dt hdr j stack t n = project ts stack t := by
  induction s generalizing n stack t with
  | last done =>
    obtain ⟨_,fits,dec⟩ := read_spec done
    cases dec with
    | last tag bound =>
      cases n with
      | zero => omega
      | succ n => simp [walk,project,guard,tag,fits]
  | @step j k sym ts first tail ih =>
    obtain ⟨_,fits,dec⟩ := read_spec first
    cases n with
    | zero => omega
    | succ n =>
      rw [List.length_cons] at room
      have rest := ih (n := n) (by omega)
      cases dec with
      | enter tag raw _ =>
        by_cases root : t.root.isNone = true <;> simp [walk,project,guard,tag,fits,raw,root,rest]
      | leave tag =>
        cases stack with
        | nil => simp [walk,project,guard,tag,fits]
        | cons node parents =>
          cases c : close t node parents <;> simp [walk,project,guard,tag,fits,c,rest]
      | property tag width inside raw _ =>
        simp only [Bool.and_eq_true,decide_eq_true_eq] at inside
        obtain ⟨size,name⟩ := inside
        cases stack with
        | nil => simp [walk,project,guard,tag,fits]
        | cons node parents =>
          simp [walk,project,guard,tag,fits,width,size,name,raw,rest]
      | nop tag => simp [walk,project,guard,tag,fits,rest]

theorem parse_eq {ts : List Token} (head : header dt = some hdr)
    (s : TokenStream dt hdr hdr.start ts) :
    parse dt = project ts [] {} := by
  unfold parse
  rw [head]
  exact s.walk_eq (by have := s.bound;omega) _ _

theorem discover_eq {ts : List Token} (head : header dt = some hdr)
    (s : TokenStream dt hdr hdr.start ts) :
    discover dt = (project ts [] {}).bind (resources dt) := by
  rw [discover,parse_eq head s]

end M0.Runtime.Fdt.Format
