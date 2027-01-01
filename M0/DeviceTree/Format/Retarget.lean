import M0.DeviceTree.Format.Cpus
import M0.DeviceTree.Format.Run

/-! Reuse the successful skip prefix of one direct lookup for another
root query. Earlier matching stems are handled explicitly. The result
does not require global uniqueness of a stem without its unit address. -/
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

variable {wanted : Name} {targetName : String}

private theorem seek_again (body : Body s xs)
    (mem : v ∈ (seek hdr target n leading xs).calls)
    (matchV : matchesName wanted v.name = true) :
    ∃ w ∈ (seek hdr target n leading xs).calls,
      (seek hdr wanted n leading xs).outcome = .found w.pos := by
  induction body generalizing n leading with
  | close => cases n <;> cases mem
  | @nop _ pos tail _ ih =>
    cases n with
    | zero => cases mem
    | succ n =>
      cases leading with
      | true => exact ih (n:=n) (leading:=true) mem
      | false =>
        rw [seek] at mem ⊢
        split at mem
        · cases mem
        rename_i none
        rw [seek,none]
        exact ih (n:=n) (leading:=false) mem
  | property _ _ ih =>
    cases n with
    | zero => cases mem
    | succ n => exact ih (n:=n) (leading:=false) mem
  | @child _ pos name inner tail _ child rest _ ih =>
    cases n with
    | zero => cases mem
    | succ n =>
      rw [seek_child child] at mem
      rw [seek_child child,seek_child child]
      split at mem
      · cases mem
      rename_i ne
      rw [ite_eq_right ne]
      cases gap : firstGap inner with
      | some => rw [gap] at mem;cases mem
      | none =>
        rw [gap] at mem
        by_cases same : matchesName wanted name = true
        · rw [ite_eq_left same]
          exact ⟨_,List.mem_cons_self,rfl⟩
        rw [ite_eq_right same]
        rcases List.mem_cons.mp mem with rfl | later
        · exact False.elim (same matchV)
        obtain ⟨w,also,found⟩ := ih (n:=n) (leading:=false) later
        exact ⟨w,List.mem_cons_of_mem _ also,found⟩

theorem retarget (valid : Valid dt doc fill)
    (mem : v ∈ (report doc targetName).calls)
    (matchV : matchesName wanted v.name = true) :
    ∃ w, (direct doc.hdr wanted doc.tokens).outcome = .found w.pos ∧
      Completed doc (ascii targetName) w := by
  have go (xs : List Token) (root : Root xs)
      (mem : v ∈ (direct doc.hdr (ascii targetName) xs).calls) :
      ∃ w ∈ (direct doc.hdr (ascii targetName) xs).calls,
        (direct doc.hdr wanted xs).outcome = .found w.pos := by
    induction root with
    | nop _ ih => exact ih mem
    | @start pos body inside =>
      exact seek_again (n:=body.length) (leading:=true) inside mem matchV
  obtain ⟨w,visited,again⟩ := go _ valid.syntaxOk mem
  exact ⟨w,again,(sequence valid (ascii targetName)).member visited⟩

theorem cpus_clean {stop depth : Nat} (valid : Valid dt doc fill) (parsed : Fdt.parse dt = some tree)
    (found : (direct doc.hdr (ascii "cpus") doc.tokens).outcome = .found j)
    (shape : shapeAt doc j = some (stop,depth)) :
    inspect doc "cpus" = some (tree.cpus,.complete tree.children) := by
  obtain ⟨xs,bad,inv,result,body,_,_,_,eq⟩ := details valid parsed found
  have clean := ((shapeAt_iff valid eq body).mp shape).1
  obtain ⟨ok,_,safe⟩ := inv.skippable clean
  rw [inspect,found]
  rw [ok,safe] at result
  exact result

/-- In particular, a /chosen search that completed a skip of /cpus
already determines the result of exhausting that node's child iterator. -/
theorem cpus_visited (valid : Valid dt doc fill) (parsed : Fdt.parse dt = some tree)
    (mem : v ∈ (report doc targetName).calls)
    (cpu : matchesName (ascii "cpus") v.name = true) :
    inspect doc "cpus" = some (tree.cpus,.complete tree.children) := by
  obtain ⟨w,found,visited⟩ := retarget valid mem cpu
  exact cpus_clean valid parsed found visited.shape

/-- A positive answer means the two required resource nodes are
among the successful skips of this one lookup. -/
def Report.coversResources (r : Report) : Bool :=
  r.calls.any (fun v => matchesName (ascii "memory") v.name) &&
    r.calls.any (fun v => matchesName (ascii "cpus") v.name)

theorem views_visited (valid : Valid dt doc fill) (parsed : Fdt.parse dt = some tree)
    (covered : (report doc targetName).coversResources = true) : views doc = some tree := by
  obtain ⟨mem,cpu⟩ := Bool.and_eq_true_iff.mp covered
  obtain ⟨_,m,same⟩ := List.any_eq_true.mp mem
  obtain ⟨_,c,matchCPU⟩ := List.any_eq_true.mp cpu
  obtain ⟨_,found,_⟩ := retarget valid m same
  simp only [views,root_agree valid parsed,memory_agree valid parsed found,
    cpus_visited valid parsed c matchCPU,bind,Option.bind_some,pure]

/-- The CPU and RAM records seen by the direct iterator model feed
the same resource computation as the original walk. No second check of
the two component lookups or the CPU iterator is needed. -/
theorem resources_visited {rs : Resources} (valid : Valid dt doc fill)
    (hit : Runtime.discover dt = some rs)
    (covered : (report doc targetName).coversResources = true) :
    (views doc).bind (resources dt) = some rs := by
  obtain ⟨tree,parsed,values⟩ := Option.bind_eq_some_iff.mp hit
  rw [views_visited valid parsed covered,Option.bind_some]
  exact values

end Library

end M0.Runtime.Fdt.Format
