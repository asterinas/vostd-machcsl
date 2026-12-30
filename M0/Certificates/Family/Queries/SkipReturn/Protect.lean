import M0.Certificates.Family.Queries.SkipReturn.Forest

/-! The only writes above a call's stack frame are the two stream words.
Use that fact to preserve every suspended frame, at any recursive depth. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 6400000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {xs ys zs : Cells} {sp cur : PAddr} {caller : Value} {c : Caller}
  {j k len mid stop limit depth : Nat} {key : Fdt.Name}

open private M0.Runtime.Reloc.Family.Queries.SkipReturn.Slot.save
  M0.Runtime.Reloc.Family.Queries.SkipReturn.Slot.write
  from M0.Certificates.Family.Queries.SkipReturn.Memory

namespace Protects
variable {p n : PAddr}

theorem trans (h : Protects xs ys sp cur) (k : Protects ys zs sp cur) :
    Protects xs zs sp cur := fun a v high clear old => k a v high clear (h a v high clear old)

theorem save : Protects xs (saved xs cur p n) sp cur :=
  fun _ _ _ sep old => M0.Runtime.Reloc.Family.Queries.SkipReturn.Slot.save old sep

theorem write : Protects xs (written xs sp cur p n 2) sp cur :=
  fun _ _ _ sep old => M0.Runtime.Reloc.Family.Queries.SkipReturn.Slot.write old sep

theorem ofKeeps (h : SkipEnter.Validate.Keeps xs ys sp) : Protects xs ys sp cur :=
  fun a v high _ => h a v high

private theorem outer {a : PAddr} {v : Value}
    (h : Protects xs ys (lower sp) cur) (layer : Layer d sp cur)
    (high : offset (sp+40) ≤ offset a) (clear : Clear sp cur a) (old : Slot xs a v) :
    Slot ys a v := by
  have hi := layer.before
  apply h a v (by omega) _ old
  refine ⟨?_,clear.2⟩
  have := layer.area.ordered
  have := layer.area.tail
  have := layer.area.clear
  obtain ⟨a,b,c,e⟩ := layer.order
  simp only [Cell.disjoint,Bool.or_eq_true,decide_eq_true_eq]
  omega

theorem up (h : Protects xs ys (lower sp) cur) (layer : Layer d sp cur)
    (ord : SkipEnter.Order sp) : Protects xs ys sp cur := by
  intro p v high
  obtain ⟨a,b,c,e⟩ := ord
  exact h.outer layer (by omega)

theorem savedCaller (h : Protects xs ys (lower sp) cur) (layer : Layer d sp cur)
    (ord : SkipEnter.Order sp) (ok : Layout sp cur) (slots : Saved xs sp c) : Saved ys sp c := by
  obtain ⟨a,b,f,g⟩ := ord
  exact ⟨h.outer layer (by omega) ok.ra slots.ra,h.outer layer (by omega) ok.s0 slots.s0,
    h.outer layer (by omega) ok.s1 slots.s1,h.outer layer (by omega) ok.s2 slots.s2,
    h.outer layer (by omega) ok.s3 slots.s3⟩

end Protects

theorem Layer.frameAt (layer : Layer d sp cur) (frame : Frame d sp cur) :
    Frame d (lower sp) cur := ⟨frame.pointer,frame.length,layer.frame.tag⟩

end M0.Runtime.Reloc.Family.Queries.SkipReturn
