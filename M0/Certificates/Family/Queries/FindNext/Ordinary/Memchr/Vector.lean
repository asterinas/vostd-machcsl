import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Spec

/-! One two-word probe in memchr_aligned. The logical search only
assumes an advance when the actual branch permits it. -/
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


def vector := rv_pc% KA.memchrAligned [29]
def residual := rv_pc% KA.memchrAligned [43]
def bump := rv_pc% KA.memchrAligned [41]
def probe (d : Data) (j index : Nat) :=
  checked (Early.read d.text (j+4 + index) 8) (Early.read d.text (j+4 + index+8) 8)
def body := rv_sites% KA.snapshot [vector,bump]

theorem probeStep (h : Bulk s r w j size index) (text : Text mask d (j+4) size)
    (hi : index+16 ≤ size) (aligned : (addr (j+4) + addr index).toNat % 8 = 0) :
    ∃ t, Family.step mask d vector s =
        some ((if probe d j index != Ascii.mask then residual else bump),t) ∧
      Bulk t r w j size index ∧ t.cells = s.cells := by
  cases s with
  | mk u xs =>
    let p := addr (j+4) + addr index
    let x := Early.read d.text (j+4 + index) 8
    let y := Early.read d.text (j+4 + index + 8) 8
    let m := x ^^^ repeated
    let n := y ^^^ repeated
    let a := ((u.set 5 (.ptr p)).set 6 (.lit x)).set 5 (.lit y)
    let b := (a.set 6 (.lit m)).set 5 (.lit n)
    let c := (b.set 7 (.lit (bias-m))).set 28 (.lit (bias-n))
    let e := (c.set 6 (.lit (mark x))).set 5 (.lit (mark y))
    let f := e.set 5 (.lit (mark x &&& mark y))
    let v := f.set 5 (.lit (checked x y))
    have name : u.get 11 = .ptr (addr (j+4)) := h.name
    have used : u.get 13 = .lit (addr index) := h.used
    have pat : a.get 15 = .lit repeated := h.pattern
    have pat' : (a.set 6 (.lit m)).get 15 = .lit repeated := h.pattern
    have sub : b.get 16 = .lit bias := h.minuend
    have sub' : (b.set 7 (.lit (bias-m))).get 16 = .lit bias := h.minuend
    have bits : f.get 17 = .lit Ascii.mask := h.mask
    obtain ⟨one,two⟩ := SkipEnter.Validate.pair (cs:=xs) text hi aligned
    refine ⟨⟨v,xs⟩,?_,⟨⟨⟨⟨⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩,h.target,h.name,h.length⟩,h.used⟩,h.stop⟩,h.pattern,h.minuend,h.mask⟩,rfl⟩
    change Family.sites mask d vector ⟨u,xs⟩ body = _
    unfold body
    rw [writeReg 5 (.simple (.add 5 11 13)) (.ptr p) (by
        intros;rw [Regs.core,Regs.simple,name,used];rfl),
      SkipEnter.byte .ld 6 5 0 (.lit x) one (by rfl),SkipEnter.byte .ld 5 5 8 (.lit y) two (by rfl),
      writeReg (r:=a) 6 (.xor 6 6 15) (.lit m) (by intros;rw [Regs.core,pat];rfl),
      writeReg (r:=a.set 6 (.lit m)) 5 (.xor 5 5 15) (.lit n) (by intros;rw [Regs.core,pat'];rfl)]
    rw [writeReg (r:=b) 7 (.simple (.sub 7 16 6)) (.lit (bias-m)) (by
        intros;rw [Regs.core,Regs.simple,sub];rfl),
      writeReg (r:=b.set 7 (.lit (bias-m))) 28 (.simple (.sub 28 16 5)) (.lit (bias-n)) (by
        intros;rw [Regs.core,Regs.simple,sub'];rfl)]
    rw [writeReg (r:=c) 6 (.or 6 7 6) (.lit (mark x)) (by intros;rfl),
      writeReg 5 (.or 5 28 5) (.lit (mark y)) (by intros;rfl),
      writeReg (r:=e) 5 (.simple (.and 5 6 5)) (.lit (mark x &&& mark y)) (by intros;rfl),
      writeReg (r:=f) 5 (.simple (.and 5 5 17)) (.lit (checked x y)) (by
        intros;rw [Regs.core,Regs.simple,bits];rfl),
      branch (r:=v) .BNE 5 17 10 (checked x y) Ascii.mask residual bump rfl h.mask]
    rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
