import M0.Certificates.Family.Queries.FindNext.Ordinary.Prefix

/-! Every cursor with eight bytes available in the checked range fits
the two symbolic offsets of a byte-reading prologue. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open Pattern (Arg)
open private M0.Runtime.Reloc.Pattern.bindParameters from M0.Certificates.Checks.Instance

variable {dt : File} {w : Window} {j limit : Nat}

private theorem assign (align : w.alignment = none) (width : w.room = 8)
    (small : j ≤ 2^32-512) (left : limit-j-8 ≤ 2^32-512) :
    ∃ params, w.parameters dt j limit = some params ∧ params.delta .origin = j ∧
      params.delta .remaining = limit-j-8 := by
  have fit : 0+0+0 ≤ 2^32-2048 := by decide
  have bounded : 0 ≤ 2^32-512 ∧ 0 ≤ 2^32-2048 ∧ limit-j-8 ≤ 2^32-512 ∧ 0 ≤ 126 ∧
      0 ≤ 2^32-512 ∧ 0 ≤ 2^32-512 ∧ 0 % 8 = 0 ∧ 0 % 8 = 0 := by omega
  unfold Window.parameters
  rw [align,width]
  change ∃ params, M0.Runtime.Reloc.Pattern.bindParameters dt (fun _ => ⟨0,0⟩)
    0 0 0 0 0 (limit-j-8) 0 0 0 0 0 j 0 = some params ∧ _
  unfold M0.Runtime.Reloc.Pattern.bindParameters
  dsimp only
  rw [dite_eq_left fit,dite_eq_left bounded]
  exact ⟨_,rfl,Nat.min_eq_left small,rfl⟩

theorem parameters (align : w.alignment = none) (width : w.room = 8)
    (small : j ≤ 2^32-512) (left : limit-j-8 ≤ 2^32-512) (room : j+8 ≤ limit) :
    ∃ params, w.parameters dt j limit = some params ∧ params.delta .origin = j ∧
      w.ptr.eval params = .ptr (addr j) ∧ w.left.eval params = .lit (addr (limit-j)) := by
  obtain ⟨params,h,pos,remaining⟩ := assign (dt:=dt) align width small left
  refine ⟨params,h,pos,?_,?_⟩
  · simp [Window.ptr,Window.position,align,Arg.eval,Pattern.Word.eval,pos,addr]
  simp only [Window.left,Arg.eval,Pattern.Word.eval,width,remaining]
  rw [show addr 8 + BitVec.ofNat 64 (limit-j-8) = addr (limit-j) by
    unfold addr
    rw [←BitVec.ofNat_add,Nat.add_sub_of_le (show 8 ≤ limit-j by omega)]]

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
