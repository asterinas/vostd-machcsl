import M0.Certificates.Family.Queries.FindNext.Ordinary.Memchr.Align

/-! After rounding up the pointer, an unaligned name uses the byte
prefix until that boundary. A long name always has room for this prefix. -/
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


def misaligned := rv_pc% KA.memchrAligned [6]
private def nonempty := rv_pc% KA.memchrAligned [9]
private def seed := rv_pc% KA.memchrAligned [10]

private def subtractCode := rv_sites% KA.snapshot [misaligned,rv_pc% KA.memchrAligned [8]]
private def testCode := rv_sites% KA.snapshot [nonempty,seed]
private def seedCode := rv_sites% KA.snapshot [seed,rv_pc% KA.memchrAligned [13]]

theorem subtract (h : Begin s r w j size)
    (rounded : s.regs.get 13 = .ptr ((addr (j+4) + 7) &&& (-8)))
    (long : 16 ≤ size) (width : size < 2^64) :
    ∃ t, Family.step mask d misaligned s = some (nonempty,t) ∧
      Current t r w j size (leadBytes (addr (j+4))) ∧ t.cells = s.cells := by
  cases s with
  | mk u xs =>
    let p := addr (j+4)
    let i := leadBytes p
    let v := u.set 13 (.lit (addr i))
    have value : u.get 13 = .ptr ((p+7) &&& (-8)) := rounded
    have name : u.get 11 = .ptr p := h.name
    have lt : i < 8 := shortLead _
    have cond : bcond .BLTU (addr i) (addr size) = true := by
      rw [show bcond .BLTU (addr i) (addr size) = decide (i < size) from
        Ascii.ult (show i < 2^64 by omega) width]
      exact decide_eq_true (by omega)
    refine ⟨⟨v,xs⟩,?_,⟨⟨⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩,h.target,h.name,h.length⟩,rfl⟩,rfl⟩
    change Family.sites mask d misaligned ⟨u,xs⟩ subtractCode = _
    unfold subtractCode
    rw [writeReg 13 (.simple (.sub 13 13 11)) (.lit (addr i)) (r:=u)
        (by intros;rw [Regs.core,Regs.simple,value,name,show addr i = Ascii.delta p from leadEq p];rfl),
      branch (r:=v) .BLTU 13 12 6 (addr i) (addr size) nonempty (rv_pc% KA.memchrAligned [8])
        rfl h.length,cond]
    rfl

private theorem positive (h : Current s r w j size index)
    (long : 16 ≤ size) (width : size < 2^64) :
    Family.step mask d nonempty s = some (seed,s) := by
  cases s with
  | mk u xs =>
    have nz : addr size ≠ 0 := by
      intro eq
      have val := natEq width
      rw [eq] at val
      change 0 = size at val
      omega
    change Family.sites mask d nonempty ⟨u,xs⟩ testCode = _
    unfold testCode
    rw [branch .BEQ 12 0 26 (addr size) 0 (rv_pc% KA.memchrAligned [18]) seed h.length rfl]
    change some (if addr size == 0 then _ else _,_) = _
    rw [beq_eq_false_iff_ne.mpr nz]
    rfl

private theorem prepare (h : Current s r w j size index) :
    ∃ t, Family.step mask d seed s = some (rv_pc% KA.memchrAligned [13],t) ∧
      Current t r w j size index ∧ t.cells = s.cells ∧
      (Loop.head 64).frame .tree t (j+4) 0 index (t.regs 17) = t := by
  cases s with
  | mk u xs =>
    let a := u.set 14 (.lit 0)
    let b := a.set 15 (.lit (-addr index))
    let v := b.set 16 (.ptr (addr (j+4)))
    have idx : a.get 13 = .lit (addr index) := h.used
    refine ⟨⟨v,xs⟩,?_,⟨⟨⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,h.ra⟩,h.target,h.name,h.length⟩,h.used⟩,rfl,?_⟩
    · change Family.sites mask d seed ⟨u,xs⟩ seedCode = _
      unfold seedCode
      rw [writeReg 14 (.simple (.addi 14 0 0)) (.lit 0) (by intros;rfl),
        writeReg (r:=a) 15 (.simple (.sub 15 0 13)) (.lit (-addr index)) (by
          intros; rw [Regs.core,Regs.simple,idx,show a.get 0 = .lit 0 from rfl,Value.sub,
            show (0:PAddr)-addr index = -addr index from BitVec.zero_sub _]),
        SkipEnter.move (r:=b) 16 11 (.ptr (addr (j+4))) h.name]
      rfl
    change Model.mk (((((v.set 15 (.lit (-addr index))).set 10 (.lit 64)).set 14
      (.lit 0)).set 16 (.ptr (addr (j+4)))).set 17 (v 17)) xs = _
    rw [preserve (show v 15 = .lit (-addr index) from rfl),preserve (show v 10 = _ from h.target),
      preserve (show v 14 = .lit 0 from rfl),preserve (show v 16 = .ptr (addr (j+4)) from rfl),preserve rfl]

theorem seedHead (h : Begin s r w j size)
    (rounded : s.regs.get 13 = .ptr ((addr (j+4) + 7) &&& (-8)))
    (long : 16 ≤ size) (width : size < 2^64) :
    ∃ t, Family.run mask d misaligned s 3 = some (rv_pc% KA.memchrAligned [13],t) ∧
      Current t r w j size (leadBytes (addr (j+4))) ∧ t.cells = s.cells ∧
      (Loop.head 64).frame .tree t (j+4) 0 (leadBytes (addr (j+4))) (t.regs 17) = t := by
  obtain ⟨t,go,live,cs⟩ := subtract (mask:=mask) (d:=d) h rounded long width
  obtain ⟨u,setup,state,keep,ready⟩ := prepare (mask:=mask) (d:=d) live
  refine ⟨u,?_,state,keep.trans cs,ready⟩
  rw [Family.run,go,Option.bind_some,Family.run,positive live long width,
    Option.bind_some,Family.run,setup]
  rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.Memchr
