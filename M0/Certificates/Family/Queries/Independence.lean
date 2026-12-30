import M0.Certificates.Family.Queries.Retarget
import M0.Certificates.Family.Patch

/-! A protected query has a single symbolic return state for every
replacement of its skipped bytes. This statement concerns only that
execution. It requires no successful parse or target scan mask. -/
namespace M0.Runtime.Reloc.Family.Queries
open MachCSL Traversal.Fields

variable {img : Image} {src : File} {kind : Search} {fields : List Hole}

def Search.returned (img : Image) (dt : File) (n : Nat) (t : Cut) : Search → Prop
  | .arguments => @Cut.advance Stack.Window.whole (Args.data img dt) (Args.start dt) n = some t ∧
      Args.Final t
  | .reservations => @Cut.advance Stack.Window.deep (Discover.data img dt) (Reserve.start dt) n = some t ∧
      Reserve.empty t = true
  | .initramfs => @Cut.advance Stack.Window.deep (Reserve.initData img dt) Reserve.initStart n = some t ∧
      Reserve.noInitrd t = true

theorem Saved.independent (q : Saved img src kind fields) :
    ∃ t, ∀ dt, Agreement (mask src fields) src dt → kind.returned img dt q.blocks t := by
  cases kind with
  | arguments =>
    letI : Stack.Window := .whole
    obtain ⟨t,run,done⟩ := Trace.advance q.checked
    refine ⟨t,fun dt a => ?_⟩
    rw [Search.returned,a.chosen]
    exact ⟨(a.args img).advance_ok run,done⟩
  | reservations =>
    letI : Stack.Window := .deep
    obtain ⟨t,run,done⟩ := Trace.advance q.checked
    refine ⟨t,fun dt a => ?_⟩
    rw [Search.returned,a.reserve]
    exact ⟨(a.memory img).advance_ok run,done⟩
  | initramfs =>
    letI : Stack.Window := .deep
    obtain ⟨t,run,done⟩ := Trace.advance q.checked
    exact ⟨t,fun _ a => ⟨(a.initrd img).advance_ok run,done⟩⟩

/-- One guard can cover a whole subtree, including names, headers and
arbitrary descendants. The last write replaces that entire region. -/
theorem Saved.replace (q : Saved img src kind fields) {p : Hole} (visible : p ∈ fields)
    (header : 40 ≤ p.start) (lo : 40 ≤ (bank src).start) (hi : finish src ≤ src.size) :
    ∃ t, ∀ (ram : RamBank) (settings : List (Setting src)) (xs : List (Payloads.Update src))
        (value : Fin (256^p.size)),
      let configured := Payloads.patch (Setting.applyAll ram settings) xs
      kind.returned img (Edit.write configured p.start p.size value) q.blocks t := by
  obtain ⟨t,stable⟩ := q.independent
  refine ⟨t,?_⟩
  intro ram settings xs value
  have base := editAgreement lo hi ram settings xs true
  have same : Agreement (mask src fields) src (Payloads.patch (Setting.applyAll ram settings) xs) :=
    ⟨base.size,base.header,fun j hj out =>
      base.bytes j hj ⟨out.1,fun f mem => out.2 f (List.mem_append_right fields mem)⟩⟩
  exact stable _ (same.write (field := p) (List.mem_append_left _ visible) header value)

end M0.Runtime.Reloc.Family.Queries
