import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Vector
import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Tail

/-! Termination of the two-word loop. Every taken back edge consumes
sixteen distinct bytes and leaves the same alignment. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr)
open SkipEnter.Validate (Text writeReg branch)
open ByteScan (Storage Loop Result search preserve)

set_option maxHeartbeats 5400000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j index n size k : Nat} {s t u : Model} {r σ : Regs} {cs : Cells}
  {p a : PAddr} {v : Value}


private def bumpCode := rv_sites% KA.snapshot [bump,residual]

private theorem more (h : Bulk s r w j size index) (hi : index+16 ≤ size)
    (width : size < 2^64) :
    ∃ t, Family.step mask d bump s =
        some ((if index+16+16 ≤ size then vector else residual),t) ∧
      Bulk t r w j size (index+16) ∧ t.cells = s.cells := by
  cases s with
  | mk u xs =>
    let a := u.set 13 (.lit (addr (index+16)))
    have used : u.get 13 = .lit (addr index) := h.used
    have test : bcond .BGEU (addr (size-16)) (addr (index+16)) = decide (index+16+16 ≤ size) := by
      change (!decide ((addr (size-16)).toNat < (addr (index+16)).toNat)) = _
      rw [natEq (show size-16 < 2^64 by omega),natEq (show index+16 < 2^64 by omega)]
      by_cases cond : index+16+16 ≤ size
      · simp [cond,show ¬size-16 < index+16 by omega]
      simp [cond,show size-16 < index+16 by omega]
    refine ⟨⟨a,xs⟩,?_,⟨⟨⟨⟨⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩,h.target,h.name,h.length⟩,rfl⟩,h.stop⟩,h.pattern,h.minuend,h.mask⟩,rfl⟩
    change Family.sites mask d bump ⟨u,xs⟩ bumpCode = _
    unfold bumpCode
    rw [writeReg 13 (.simple (.addi 13 13 16)) (.lit (addr (index+16))) (by
        intros;rw [Regs.core,Regs.simple,used,Value.add]
        simp only [addr,BitVec.ofNat_add];rfl),
      branch (r:=a) .BGEU 14 13 (-0x32) (addr (size-16)) (addr (index+16))
        vector residual h.stop rfl,test]
    simp only [decide_eq_true_eq]

theorem scan {s : Model} {index : Nat} (h : Bulk s r w j size index) (text : Text mask d (j+4) size)
    (hi : index+16 ≤ size) (aligned : (addr (j+4) + addr index).toNat % 8 = 0)
    (free : Clear d j index) : Complete mask d w r j size vector s := by
  obtain ⟨t,go,live,cs⟩ := probeStep h text hi aligned
  by_cases clean : probe d j index = Ascii.mask
  · rw [ite_eq_right (by simp [clean])] at go
    have skip := free.advance clean
    have nextAlign : (addr (j+4) + addr (index+16)).toNat % 8 = 0 := by
      rw [show addr (index+16) = addr index+16 by simp only [addr,BitVec.ofNat_add];rfl,
        ←BitVec.add_assoc,BitVec.toNat_add]
      change ((_ : PAddr).toNat + 16) % 2^64 % 8 = 0
      omega
    have width : size < 2^64 := by have := text.inside;have := text.small;omega
    obtain ⟨u,advance,state,keep⟩ := more (mask:=mask) (d:=d) live hi width
    by_cases room : index+16+16 ≤ size
    · rw [ite_eq_left room] at advance
      exact ((scan state text room nextAlign skip).step advance keep).step go cs
    rw [ite_eq_right room] at advance
    exact ((tail state.toCurrent text skip hi).step advance keep).step go cs
  rw [ite_eq_left (bne_iff_ne.mpr clean)] at go
  exact (tail live.toCurrent text free (by omega)).step go cs
termination_by size - index

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
