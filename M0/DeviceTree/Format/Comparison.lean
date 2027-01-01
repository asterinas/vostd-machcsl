import M0.DeviceTree.Format.Visits
import M0.DeviceTree.Format.Link
import M0.Certificates.Family.Queries.FindNext.Route
import M0.Certificates.Family.Queries.FindNext.Ordinary.Admission

/-! Compare the actual query key and the symbolic reads once per lookup.
A completed visit already witnesses a name mismatch in the token stream. -/
namespace M0.Runtime.Fdt.Format.Library
open MachCSL M0.Runtime.Reloc M0.Runtime.Reloc.Family
open M0.Runtime.Reloc.Family.Queries

set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

variable {dt : File} {doc : Document} {fill : Fill} {target : Name} {v : Visit}
  {a : FindNext.SiteInfo} {img : Image} {rs : Resources}

/-- Identify the name from the token at this exact byte position. The
structural decoder uses the same string, even with repeated sibling stems. -/
theorem Completed.tree (h : Completed doc target v) (valid : Valid dt doc fill)
    (hit : Runtime.discover dt = some rs) :
    SkipEnter.Function.Tree dt (scanMask dt) doc.hdr.stop v.pos v.stop v.depth v.name true := by
  obtain ⟨name,tree⟩ := valid.tree ((valid.scan_shape hit v.pos).trans h.shape)
  obtain ⟨_,front,inner,after,eq,_⟩ := valid.syntaxOk.locate h.token
  have bytes := valid.bytes
  rw [eq] at bytes
  cases bytes.drop.2 with
  | step first _ =>
    obtain ⟨_,_,read⟩ := read_spec first
    cases read with
    | enter _ raw _ =>
      have same := Option.some.inj (tree.name.cstr.symm.trans raw)
      rw [←same]
      exact tree

variable [Stack.Window] {lib : FindNext.Library}

def ready (lib : FindNext.Library) (a : FindNext.SiteInfo) (img : Image)
    (dt : File) (target : Name) : Bool :=
  lib.paths.any fun x =>
    decide (x.frame.stack = a.stack ∧ x.frame.cursor = a.cursor ∧ x.frame.out = a.out ∧
      x.frame.key.path = a.key.path ∧ x.frame.key.width = a.key.width) &&
    FindNext.Ordinary.preflight x (scanMask dt) img dt target

/-- Only the two symbolic-offset bounds and the local recursion budget
remain per visit. The name contents, tag and padding need no second parse. -/
def fits (a : FindNext.SiteInfo) (limit : Nat) (v : Visit) : Bool :=
  decide (v.pos ≤ 2^32-512 ∧ limit-v.pos-8 ≤ 2^32-512 ∧ 80*(v.depth+1)+192 ≤ a.top)

def supports (lib : FindNext.Library) (a : FindNext.SiteInfo) (img : Image)
    (dt : File) (target : Name) (limit : Nat) (vs : List Visit) :=
  ready lib a img dt target && vs.all (fits a limit)

theorem Completed.comparison (h : Completed doc target v) (valid : Valid dt doc fill)
    (hit : Runtime.discover dt = some rs) (code : ready lib a img dt target = true)
    (room : fits a doc.hdr.stop v = true) :
    (lib.paths.any fun x => x.matchesAt a img dt (scanMask dt) v.pos doc.hdr.stop) = true := by
  obtain ⟨x,mem,ok⟩ := List.any_eq_true.mp code
  obtain ⟨abi,pre⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small,left,_⟩ := of_decide_eq_true room
  have size : dt.size < 2^32 := by
    rw [←valid.constructor_checks.2]
    exact BitVec.isLt _
  exact List.any_eq_true.mpr ⟨x,mem,Bool.and_eq_true_iff.mpr
    ⟨abi,FindNext.Ordinary.accepts_of_tree pre (h.tree valid hit)
      (Limits.of_header valid.head).inside size small left h.named h.different⟩⟩

end M0.Runtime.Fdt.Format.Library
