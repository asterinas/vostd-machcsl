import M0.Certificates.Family.Queries.SkipReturn.Link
import M0.Certificates.Family.Queries.FindTail.Inspect
import M0.Certificates.Family.Queries.FindTail.Store

/-! The caller writes its miss result, leaving all thirteen spill slots and the advanced stream live. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn.Search
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {xs ys zs : Cells} {sp cur out : PAddr} {caller : Value} {c : Caller}
  {j k len mid stop limit depth : Nat} {key : Fdt.Name}

def returned := rv_pc% KA.nodeFind [355]
def retry := rv_pc% KA.nodeFind [332]
def slot (sp : PAddr) (i : Fin 13) := (sp+80) + addr (328 - i.val*8)
def value (xs : Cells) (sp : PAddr) (i : Fin 13) :=
  (lookup (offset (slot sp i)) 8 xs).getD (.lit 0)

def Live (xs : Cells) (sp cur out : PAddr) (i : Fin 13) :=
  let a := slot sp i
  legal a 8 Stack.localBank = true ∧ inStack a 8 = true ∧
    (lookup (offset a) 8 xs).isSome = true ∧
    offset (sp+72)+8 ≤ offset a ∧ Clear sp cur a ∧
    Cell.disjoint ⟨offset (out+0),8,.lit 0⟩ ⟨offset a,8,.lit 0⟩ = true

structure Context (d : Data) (xs : Cells) (sp cur out : PAddr) (c : Caller) : Prop where
  miss : c.ra = FindTail.miss
  result : c.s0 = .lit out
  writable : Writable d (out+0) 8
  separate : offset (out+0)+8 ≤ offset (cur+0) ∨ offset (cur+8)+8 ≤ offset (out+0)
  live : ∀ i : Fin 13, Live xs sp cur out i
  link : value xs sp 0 = .lit returned
  base : value xs sp 1 = .lit out
  cursor : value xs sp 2 = .lit cur
  count : value xs sp 5 = .lit 4
  child : value xs sp 6 = .lit 0x01000000

def rejected (cs : Cells) (out : PAddr) :=
  (Cell.mk (offset (out+0)) 8 (.lit 0)).put cs

theorem Context.kept (h : Context d xs sp cur out c) (safe : Protects xs ys sp cur)
    (i : Fin 13) : Slot (rejected ys out) (slot sp i) (value xs sp i) := by
  obtain ⟨a,b,known,hi,clear,apart⟩ := h.live i
  refine Slot.put (safe _ _ hi clear ⟨a,b,?_⟩) _ apart
  unfold value
  cases eq : lookup (offset (slot sp i)) 8 xs with
  | some _ => rfl
  | none => rw [eq] at known; exact False.elim ((by decide : false ≠ true) known)

open private M0.Runtime.Reloc.Family.Queries.FindTail.missCode_eq
  M0.Runtime.Reloc.Family.Queries.FindTail.missCode
  from M0.Certificates.Family.Queries.FindTail.Store

theorem Context.signal (h : Context d xs sp cur out c) (post : Output s sp cur c j len) :
    Family.step mask d (jumpPc c.ra) s =
      some (FindTail.restore,⟨s.regs,rejected s.cells out⟩) := by
  have link : jumpPc c.ra = FindTail.miss := by
    rw [h.miss]
    exact Ascii.jump_eq (by decide +kernel)
  have dest := post.s0.trans h.result
  rw [link,M0.Runtime.Reloc.Family.Queries.FindTail.missCode_eq]
  cases s with
  | mk r cs =>
    unfold M0.Runtime.Reloc.Family.Queries.FindTail.missCode
    have base : r.get 8 = .lit out := dest
    rw [storeStep .sd 8 0 0 (.lit 0) h.writable (by rw [base]; rfl)]
    rfl

end M0.Runtime.Reloc.Family.Queries.SkipReturn.Search
