import M0.Certificates.Family.Mixed.Link
import M0.Certificates.Family.Copy

/-! A mixed tree may have no enabled CPU. The representative differs
only in editable fields. It supplies the actual nonempty ISA run, and
its branch proofs can be used by any permitted target of the original
template. Nothing here produces an execution for an empty selection. -/
namespace M0.Runtime.Reloc.Family.Mixed
open MachCSL Feature Feature.Mixed

set_option maxHeartbeats 4400000
set_option maxRecDepth 32768

variable {img : Image} {base src dt : File} {q : Child.Schedule} {p : Script}

private theorem paintEq (a : Edit.packed base) (b : Edit.packed src) (same : src.size = base.size)
    {pos : Nat} {width : StatusWidth} (bound : pos + width.size ≤ base.size) (bit : Bool) :
    hit base dt pos bit width = hit src dt pos bit width := by
  have txt : Fdt.be (paint base pos bit width) pos width.size =
      Fdt.be (paint src pos bit width) pos width.size := by
    unfold paint
    rw [Edit.read_write a pos width.size _ bound (by cases width <;> cases bit <;> decide),
      Edit.read_write b pos width.size _ (by omega) (by cases width <;> cases bit <;> decide)]
  have eq := bytes_of_be txt
  apply Bool.eq_iff_iff.mpr
  simp only [hit,List.all_eq_true,List.mem_range]
  exact ⟨fun f j hj => by rw [← eq j hj]; exact f j hj,
    fun f j hj => by rw [eq j hj]; exact f j hj⟩

private theorem supports (a : Edit.packed base) (b : Edit.packed src) (same : src.size = base.size)
    (ok : p.stable base = true) (allowed : p.supports src dt = true) : p.supports base dt = true := by
  have safe := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  have eq (x : Step) (hx : x ∈ p.steps) :
      x.allowed base dt = x.allowed src dt ∧ x.enabled base dt = x.enabled src dt := by
    cases x with
    | span | intersect | scan => exact ⟨rfl,rfl⟩
    | choice r =>
      have room : r.pos + r.width.size ≤ base.size ∧ (probeMask base).outside r.pos r.width.size :=
        of_decide_eq_true (safe _ hx)
      simp only [Step.allowed,Step.enabled,Choice.supports,Choice.enabled,
        paintEq (dt := dt) (width := r.width) a b same room.1,true_and]
  simp only [Script.supports,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at allowed ⊢
  obtain ⟨x,hx,en⟩ := allowed.2
  exact ⟨fun y hy => (eq y hy).1.trans (allowed.1 y hy),x,hx,(eq x hx).2.trans en⟩

private theorem chain {h : Mask} (a : Agreement h base src) (b : Agreement h src dt) :
    agrees h base dt = true :=
  Agreement.agrees ⟨b.size.trans a.size,fun j hj => (b.header j hj).trans (a.header j hj),
    fun j hj out => (b.bytes j (a.size.symm ▸ hj) out).trans (a.bytes j hj out)⟩

theorem Profile.rebase (u : Profile img base q p) (stable : p.stable base = true)
    (scan : agrees (scanMask base) base src = true)
    (fixed : agrees (mask base p.steps) base src = true)
    (layout : scanMask src = scanMask base) (edit : probeMask src = probeMask base)
    (geometry : bankSignature src = bankSignature base)
    (a : Edit.packed base) (b : Edit.packed src) : Profile img src q p := by
  intro dt chosen
  apply u
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at chosen ⊢
  obtain ⟨⟨⟨⟨h,g⟩,eq⟩,allow⟩,cpu⟩ := chosen
  rw [layout] at h
  rw [mask,edit,← mask] at g
  have first := Agreement.check scan
  exact ⟨⟨⟨⟨chain first (Agreement.check h),chain (Agreement.check fixed) (Agreement.check g)⟩,
    eq.trans geometry⟩,supports a b first.size stable allow⟩,cpu⟩

end M0.Runtime.Reloc.Family.Mixed
