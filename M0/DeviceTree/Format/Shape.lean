import M0.DeviceTree.Format.Mask
import M0.DeviceTree.Format.Subtree

/-! The token structure alone determines whether a node can be
skipped under a mask made from property payloads. A successful
resource lookup supplies these facts for the two M0 masks. -/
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

variable {stop depth : Nat} {rs : Resources}

private theorem classify_all {allow : Token → Bool} (h : xs.all allow = true) :
    classify hdr allow j xs = classify hdr (fun _ => true) j xs := by
  cases xs with
  | nil => rfl
  | cons tok tail =>
    obtain ⟨p,sym⟩ := tok
    cases sym with
    | enter name =>
      rw [List.all_cons] at h
      obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp h
      have take (n : Nat) : (tail.take n).all allow = true :=
        List.all_eq_true.mpr fun t mem =>
          List.all_eq_true.mp rest t (List.mem_of_mem_take mem)
      rw [classify,classify]
      split
      · cases Library.skip 0 tail <;> simp [head,take]
      rfl
    | _ => rfl

theorem Valid.shape (v : Valid dt doc fill) (cover : Covered doc.tokens mask) (j : Nat) :
    nodeAt dt doc mask j = shapeAt doc j := by
  have sub := List.dropWhile_suffix (l := doc.tokens) (fun t => decide (t.pos < j))
  exact classify_all (List.all_eq_true.mpr fun _ mem => v.visible cover (sub.subset mem))

theorem shapeAt_iff {front inner after : List Token} (v : Valid dt doc fill)
    (eq : doc.tokens = front ++ (⟨j,.enter key⟩ :: (inner ++ after)))
    (body : Body {} inner) :
    shapeAt doc j = some (stop,depth) ↔ firstGap inner = none ∧
      position doc.hdr after - 4 = stop ∧ peak inner = depth := by
  have bytes := v.bytes
  rw [eq] at bytes
  rw [shapeAt,eq,bytes.drop.1,classify,ite_eq_left rfl,Library.skip_append body]
  cases h : firstGap inner <;> simp [Library.afterClose]

theorem Valid.scan_shape (v : Valid dt doc fill) (hit : Runtime.discover dt = some rs) (j : Nat) :
    nodeAt dt doc (scanMask dt) j = shapeAt doc j :=
  v.shape (v.covered hit true) j

theorem Valid.probe_shape (v : Valid dt doc fill) (hit : Runtime.discover dt = some rs) (j : Nat) :
    nodeAt dt doc (probeMask dt) j = shapeAt doc j :=
  v.shape (v.covered hit false) j

theorem Valid.scan_decode (v : Valid dt doc fill) (hit : Runtime.discover dt = some rs)
    (part : shapeAt doc j = some (stop,depth)) :
    SkipEnter.Function.Tree.decode dt (scanMask dt) doc.hdr.stop j true = some (stop,depth) :=
  v.decoded ((v.scan_shape hit j).trans part)

end M0.Runtime.Fdt.Format
