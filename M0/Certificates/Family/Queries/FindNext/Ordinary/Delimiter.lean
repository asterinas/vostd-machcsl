import M0.Certificates.Family.Queries.FindNext.Ordinary.Bounds

/-! Load the one-byte '@' delimiter from the iterator, then dispatch on
the number of bytes remaining before the end of the node name. -/
namespace M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Writable storeStep)
open SkipReturn (Slot assign)
open SkipEnter (load move)
open SkipReturn.Search (slot value)
open Pattern (Arg Params)
set_option maxHeartbeats 5800000
set_option maxRecDepth 65536

variable [Stack.Window] {img : Image} {dt : File} {mask : Mask} {w : Window} {d : Data}
  {j limit len n m k size : Nat} {s t u : Model} {r : Regs} {xs ys zs : Cells}
  {p a : PAddr} {v : Value} {name : Fdt.Name}

open SkipEnter.Validate (branch writeReg)

structure PatternByte (s : Model) (r : Regs) (w : Window) (j size : Nat) : Prop
    extends Bounds s r w j size where
  width : s.regs.get 9 = .lit 1
  text : s.regs.get 18 = .lit (bp w+208)
  delimiter : s.regs.get 19 = .lit 64
  negative : s.regs.get 24 = .lit (-addr size)
  limit : s.regs.get 25 = .lit 15

private def code := rv_sites% KA.snapshot [rv_pc% KA.splitNext [26],rv_pc% KA.splitNext [33]]

private theorem sameOffset (w : Window) (x : PAddr) (k : Nat) (eq : x = addr (k*8)) :
    offset (bp w+x) = offset (bp w+addr (k*8))+0 := by rw [eq,Nat.add_zero]

theorem delimiter (h : Bounds s r w j size) (space : Space d w) :
    ∃ t, Family.step mask d (rv_pc% KA.splitNext [26]) s = some (rv_pc% KA.splitNext [34],t) ∧
      PatternByte t r w j size ∧ t.cells = s.cells := by
  cases s with
  | mk u xs =>
    have flag : fetch d xs .lbu (.lit (bp w+216)) = some (.lit 1) :=
      h.frame.byte (a:=bp w+216) (k:=27) (bytes:=1) (word:=1) (n:=0) space.flag
        (by simp [fields]) (sameOffset w 216 27 rfl) (by decide)
    have text : fetch d xs .lbu (.lit (bp w+208)) = some (.lit 64) :=
      h.frame.byte (a:=bp w+208) (k:=26) (bytes:=8) (word:=0x4000000040) (n:=0) space.mark
        (by simp [fields]) (sameOffset w 208 26 rfl) (by decide)
    let a := u.set 9 (.lit 1)
    let b := a.set 18 (.lit (bp w+208))
    let c := b.set 10 (.lit (bp w+208+1))
    let e := c.set 19 (.lit 64)
    let f := e.set 24 (.lit (-addr size))
    let t := f.set 25 (.lit 15)
    have start : a.get 8 = .lit (bp w+160) := h.iter
    have pos : c.get 10 = .lit (bp w+208+1) := rfl
    have last : e.get 23 = .lit (addr size) := h.right
    have arg : bp w + 160 + (56#12).signExtend 64 = bp w + 216 := by rw [BitVec.add_assoc];rfl
    have endAt : bp w + 208 + 1 + (0xfff#12).signExtend 64 = bp w + 208 := by
      rw [BitVec.add_assoc,show (1:PAddr) + (0xfff#12).signExtend 64 = 0 from rfl]
      exact BitVec.add_zero _
    refine ⟨⟨t,xs⟩,?_,⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    change Family.sites mask d (rv_pc% KA.splitNext [26]) ⟨u,xs⟩ code = _
    unfold code
    rw [loadByte 9 8 56 1 h.iter arg flag,
      writeReg 18 (.simple (.addi 18 8 48)) (.lit (bp w+208)) (r:=a) (by
        intros
        rw [Regs.core,Regs.simple,start,Value.add,BitVec.add_assoc];rfl),
      writeReg 10 (.simple (.add 10 18 9)) (.lit (bp w+208+1)) (by intros;rfl),
      loadByte 19 10 0xfff 64 pos endAt text,
      writeReg 24 (.simple (.sub 24 0 23)) (.lit (-addr size)) (r:=e) (by
        intros
        rw [Regs.core,Regs.simple,last,show e.get 0 = .lit 0 from rfl,Value.sub,
          show (0:PAddr) - addr size = -addr size from BitVec.zero_sub _]),
      writeReg 25 (.simple (.addi 25 0 15)) (.lit 15) (by intros;rfl)]
    rfl

def dispatch (size : Nat) :=
  if 15 < size then rv_pc% KA.splitNext [46] else rv_pc% KA.splitNext [37]

structure Seeking (s : Model) (r : Regs) (w : Window) (j size : Nat) : Prop
    extends PatternByte s r w j size where
  name : s.regs.get 11 = .ptr (addr (j+4))
  length : s.regs.get 12 = .lit (addr size)

private def dispatchCode := rv_sites% KA.snapshot [rv_pc% KA.splitNext [34],rv_pc% KA.splitNext [37]]

theorem dispatchName (h : PatternByte s r w j size) (small : size < 2^64) :
    ∃ t, Family.step mask d (rv_pc% KA.splitNext [34]) s = some (dispatch size,t) ∧
      Seeking t r w j size ∧ t.cells = s.cells := by
  cases s with
  | mk u xs =>
    let a := u.set 12 (.lit (addr size))
    let t := a.set 11 (.ptr (addr (j+4)))
    have last : u.get 23 = .lit (addr size) := h.right
    have zero : u.get 22 = .lit 0 := h.pos
    have pos : a.get 22 = .lit 0 := h.pos
    have ptr : a.get 20 = .ptr (addr (j+4)) := h.ptr
    have branchEq : bcond .BLTU 15 (addr size) = decide (15 < size) := by
      change decide ((15:PAddr).toNat < (addr size).toNat) = _
      rw [natEq small];rfl
    refine ⟨⟨t,xs⟩,?_,⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,
      h.ptr,h.left,h.pos,h.right⟩,h.width,h.text,h.delimiter,h.negative,h.limit⟩,rfl,rfl⟩,rfl⟩
    change Family.sites mask d (rv_pc% KA.splitNext [34]) ⟨u,xs⟩ dispatchCode = _
    unfold dispatchCode
    rw [writeReg 12 (.simple (.sub 12 23 22)) (.lit (addr size)) (r:=u) (by
        intros;rw [Regs.core,Regs.simple,last,zero,Value.sub,show addr size-0 = addr size from BitVec.sub_zero _]),
      writeReg 11 (.simple (.add 11 20 22)) (.ptr (addr (j+4))) (r:=a) (by
        intros;rw [Regs.core,Regs.simple,ptr,pos,Value.add,show addr (j+4)+0 = addr (j+4) from BitVec.add_zero _]),
      branch (r:=t) .BLTU 25 12 32 15 (addr size) (rv_pc% KA.splitNext [46]) (rv_pc% KA.splitNext [37])
        h.limit rfl,branchEq]
    simp only [decide_eq_true_eq,dispatch]

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
