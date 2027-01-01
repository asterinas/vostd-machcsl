import M0.Certificates.Family.Queries.FindNext.Ordinary.Push
import M0.Certificates.Family.Queries.FindNext.Ordinary.Calc

/-! The iterator starts with the entire name available and no bytes
examined. Both range tests in split::next therefore pass. -/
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

open SkipEnter.Validate (writeReg)

structure Bounds (s : Model) (r : Regs) (w : Window) (j size : Nat) : Prop
    extends Inside s r w j size where
  ptr : s.regs.get 20 = .ptr (addr (j+4))
  left : s.regs.get 21 = .lit (addr size)
  pos : s.regs.get 22 = .lit 0
  right : s.regs.get 23 = .lit (addr size)

theorem iterWord (area : Area d w) (h : Frame (bp w) (fields j size) xs)
    (k : BitVec 12) (i : Nat) (v : Value) (small : i < 27 := by decide)
    (haveWord : Field.mk i 8 v ∈ fields j size := by simp [fields])
    (off : (160:PAddr)+k.signExtend 64 = addr (i*8) := by decide +kernel) :
    fetch d xs .ld (.lit ((bp w+160)+k.signExtend 64)) = some v := by
  rw [BitVec.add_assoc,off]
  exact (h.read (area.word ⟨i,small⟩) haveWord).load

private def code := rv_sites% KA.snapshot [rv_pc% KA.splitNext [18],rv_pc% KA.splitNext [26]]

theorem bounds (h : Inside s r w j size) (area : Area d w) :
    ∃ t, Family.step mask d (rv_pc% KA.splitNext [18]) s = some (rv_pc% KA.splitNext [26],t) ∧
      Bounds t r w j size ∧ t.cells = s.cells := by
  cases s with
  | mk u xs =>
    let a := u.set 21 (.lit (addr size))
    let b := a.set 22 (.lit 0)
    let c := b.set 23 (.lit (addr size))
    let e := c.set 20 (.ptr (addr (j+4)))
    let f := e.set 10 (.lit 0)
    let g := f.set 11 (.lit 0)
    let t := g.set 10 (.lit 0)
    have frame : Frame (bp w) (fields j size) xs := h.frame
    have l : e.integer (.sltu 21 23) = some (.lit 0) := by
      change some (Value.lit (if (addr size).ult (addr size) then 1 else 0)) = _
      simp [BitVec.ult]
    have u' : f.integer (.sltu 23 22) = some (.lit 0) := by
      change some (Value.lit (if (addr size).ult 0 then 1 else 0)) = _
      simp [BitVec.ult]
    refine ⟨⟨t,xs⟩,?_,⟨⟨h.stack,h.iter,h.frame,h.kept⟩,rfl,rfl,rfl,rfl⟩,rfl⟩
    change Family.sites mask d (rv_pc% KA.splitNext [18]) ⟨u,xs⟩ code = _
    unfold code
    rw [load 21 8 24 (.lit (addr size)) h.iter (iterWord area frame 24 23 _),
      load (r:=a) 22 8 32 (.lit 0) h.iter (iterWord area frame 32 24 _),
      load (r:=b) 23 8 40 (.lit (addr size)) h.iter (iterWord area frame 40 25 _),
      load (r:=c) 20 8 16 (.ptr (addr (j+4))) h.iter (iterWord area frame 16 22 _),
      alu 10 (.sltu 21 23) (.lit 0) l,alu 11 (.sltu 23 22) (.lit 0) u',
      writeReg 10 (.or 10 10 11) (.lit 0) (by intros;rfl)]
    rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
