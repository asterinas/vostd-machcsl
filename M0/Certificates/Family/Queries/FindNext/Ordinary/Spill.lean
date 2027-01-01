import M0.Certificates.Family.Queries.FindNext.Ordinary.Rack

/-! The split routine saves eleven callee-saved registers and the return
address. It allocates no additional state outside this 96-byte frame. -/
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

def base (w : Window) := SkipEnter.Validate.base (bp w)
def spills (r : Regs) : List Field :=
  [⟨0,8,r.get 26⟩,⟨1,8,r.get 25⟩,⟨2,8,r.get 24⟩,
   ⟨3,8,r.get 23⟩,⟨4,8,r.get 22⟩,⟨5,8,r.get 21⟩,
   ⟨6,8,r.get 20⟩,⟨7,8,r.get 19⟩,⟨8,8,r.get 18⟩,
   ⟨9,8,r.get 9⟩,⟨10,8,r.get 8⟩,⟨11,8,r.get 1⟩]

omit [Stack.Window] in
theorem spills_ok (r : Regs) : Ordered 0 12 (spills r) := by simp [Ordered,spills]

structure Inside (s : Model) (r : Regs) (w : Window) (j size : Nat) : Prop where
  stack : s.regs.get 2 = .lit (base w)
  iter : s.regs.get 8 = .lit (bp w+160)
  frame : Frame (bp w) (fields j size) s.cells
  kept : Frame (base w) (spills r) s.cells

theorem spillOff (area : Area d w) (i : Fin 12) :
    offset (base w + addr (i.val*8)) = offset (base w) + i.val*8 := by
  rw [Nat.mul_comm]
  exact area.utf.off i

theorem spillWritable (area : Area d w) (i : Fin 12) :
    Writable d (base w + addr (i.val*8)) 8 := by
  rw [Nat.mul_comm]
  exact area.utf.spill i

theorem Frame.above (area : Area d w) (frame : Frame (base w) (spills r) xs)
    (sep : Separate ys) (keep : Survives xs ys m n) (past : offset (bp w) ≤ m) :
    Frame (base w) (spills r) ys := by
  apply frame.keep sep keep
  intro f hf
  have bounds := (spills_ok r).1 f hf
  have off : (f.place (base w)).pos = offset (base w) + f.word*8 :=
    spillOff area ⟨f.word,bounds.2.1⟩
  have endAt : offset (base w)+96 = offset (bp w) := area.spill
  rw [off]
  change _+f.bytes ≤ m ∨ _
  omega

theorem pushFrames (area : Area d w) (frame : Frame (bp w) (fields j size) xs) :
    let ys := plant (base w) (spills r) xs
    Frame (base w) (spills r) ys ∧ Frame (bp w) (fields j size) ys ∧ Still w xs ys := by
  obtain ⟨save,safe⟩ := batch (spillOff area) (by decide : 12 ≤ 12) (spills_ok r) frame.separate
  have endAt : offset (base w)+96 = offset (bp w) := area.spill
  have highAt := area.high
  refine ⟨save,frame.keep save.separate safe ?_,.lower safe (by omega) (by omega)⟩
  intro f hf
  have bound := (ordered j size).1 f hf
  have off : (f.place (bp w)).pos = offset (bp w) + f.word*8 :=
    area.off ⟨f.word,by omega⟩
  rw [off]
  omega

theorem loadByte {i : Site} {tail : List Site} {pc : PAddr}
    (rd rs : BitVec 5) (k : BitVec 12) (y : PAddr)
    (src : r.get rs = .lit p) (index : p + k.signExtend 64 = a)
    (read : fetch d xs .lbu (.lit a) = some (.lit y))
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .load .lbu rd rs k := by kernel_rfl)
    (nz : rd != 0#5 := by decide +kernel) :
    Family.sites mask d pc ⟨r,xs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd (.lit y),xs⟩ tail := by
  have free : permits mask ⟨r,xs⟩ i.act = true := by rw [kind,permits,src]; rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,ite_eq_left nz,src,Value.add,index,read,bind,Option.bind]
  rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
