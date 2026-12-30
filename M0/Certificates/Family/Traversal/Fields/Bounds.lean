import M0.Certificates.Family.Traversal.Fields.Link
import M0.Certificates.Family.Parser

/-! Boundaries preserved by a successful guarded lookup. The selected
CPU kinds may change. The search lengths and each iterator's parent,
input cursor, output cursor, name length and block count are fixed. -/
namespace M0.Runtime.Reloc.Family.Traversal.Fields
open MachCSL

variable {img : Image} {src dt : File} {fields : List Hole} {n : Nat}

/-- The header and RAM layout agree even when the structure tokens
themselves change. No target ISA or query result is implied. -/
structure Bounds (c : Cache img src fields) (t : Family.Traversal img dt n) : Prop where
  valid : Match src dt fields
  ram : t.memoryBlocks = c.blocks
  entry : t.route.lookupBlocks = c.route.lookupBlocks
  parent : t.route.children.parent = c.route.children.parent
  first : t.route.children.start = c.route.children.start
  steps : t.route.children.items.map Child.Item.step = c.route.children.items.map Child.Item.step

theorem Cache.bounds (c : Cache img src fields) {t : Family.Traversal img dt n}
    (ok : c.derive img dt n = some t) : Bounds c t := by
  unfold Cache.derive at ok
  split at ok
  · rename_i hit
    cases ok
    refine ⟨Match.check (Bool.and_eq_true_iff.mp hit).1,rfl,rfl,rfl,rfl,?_⟩
    change (c.route.children.items.map (classify img dt)).map Child.Item.step = _
    rw [List.map_map]
    rfl
  contradiction

/-- A suggested suffix ends at the structure-block boundary in both
files. This claim concerns the checked byte interval only. The target
parser may see different subtrees within that interval. -/
theorem Bounds.suffix {c : Cache img src fields} {t : Family.Traversal img dt n}
    (b : Bounds c t) {part : Hole} (tail : afterBindings src = some part) :
    ∃ h, Fdt.header src = some h ∧ Fdt.header dt = some h ∧
      part.start < h.stop ∧ part.start + part.size = h.stop := by
  unfold afterBindings at tail
  obtain ⟨h,hdr,tail⟩ := Option.bind_eq_some_iff.mp tail
  refine ⟨h,hdr,b.valid.agree.header_eq.trans hdr,?_⟩
  obtain ⟨tree,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨_,cpu⟩,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨_,ram⟩,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨i,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  by_cases lt : i < h.stop
  · simp [lt,guard] at tail
    subst part
    exact ⟨lt,Nat.add_sub_of_le (Nat.le_of_lt lt)⟩
  simp [lt,guard] at tail
  cases tail

end M0.Runtime.Reloc.Family.Traversal.Fields
