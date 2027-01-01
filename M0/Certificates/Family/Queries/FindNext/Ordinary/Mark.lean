import M0.Certificates.Family.Queries.FindNext.Ordinary.Found

/-! The one-byte memcmp inside split compares a DTB byte with a stack
byte. Its loop increment and return are shared with the other two calls. -/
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

open ByteScan (Storage preserve)
open Allocation.Processors

open private M0.Runtime.Reloc.Family.Queries.ByteCompare.advancePair
  M0.Runtime.Reloc.Family.Queries.ByteCompare.returnsEqual
  M0.Runtime.Reloc.Family.Queries.ByteCompare.head
  from M0.Certificates.Family.Queries.ByteCompare.Proof
open private M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.sameOffset
  from M0.Certificates.Family.Queries.FindNext.Ordinary.Delimiter

private def left (j k : Nat) : ByteCompare.Input := ⟨.tree,j+4+k⟩
private def right (w : Window) : ByteCompare.Input := ⟨.image,(bp w+208).toNat⟩

omit [Stack.Window] in
private theorem framed (h : MarkArgs s w j k) :
    ByteCompare.frame s (left j k) (right w) 1 markRet = s := by
  cases s with
  | mk r xs =>
    have ra : r 1 = .lit markRet := h.ra
    have x : r 10 = (left j k).addr := h.key
    have y : r 11 = (right w).addr := by
      simp only [right,ByteCompare.Input.addr,Storage.address,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      exact h.ref
    have z : r 12 = .lit (Ascii.idx 1) := h.one
    simp only [ByteCompare.frame,preserve ra,preserve x,preserve y,preserve z]

theorem pointerByte {i : Site} {tail : List Site} {pc : PAddr} (rd rs : BitVec 5)
    (h : r.get rs = .ptr p)
    (read : Nop.byte mask d xs .lbu (p+0) v)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .load .lbu rd rs 0 := by kernel_rfl)
    (nz : rd != 0#5 := by decide +kernel) :
    Family.sites mask d pc ⟨r,xs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd v,xs⟩ tail := by
  have free : permits mask ⟨r,xs⟩ i.act = true := by
    rw [kind,permits]
    simp only [h,Value.add]
    exact decide_eq_true read.1
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,ite_eq_left nz,h,Value.add]
  change ((fetch d xs .lbu (.ptr (p+0))).bind (fun x =>
    some (_,Model.mk (r.set rd x) xs))).bind _ = _
  rw [read.2];rfl

private def reads := rv_sites% KA.snapshot [rv_pc% KA.memcmp [1],rv_pc% KA.memcmp [4]]

private theorem bytes (h : Test s r w j size k) (args : MarkArgs s w j k)
    (space : Space d w) (name : SkipEnter.Validate.Text mask d (j+4) size)
    (lt : k < size) (eq : d.text (j+4+k) = 64) :
    Family.step mask d Compare.pc s = some (Compare.stepPC,ByteCompare.pair s 64 64) := by
  have a : Nop.byte mask d s.cells .lbu (addr (j+4+k)+0) (.lit 64) := by
    have inside := name.inside
    have read := Storage.read (h:=mask) (d:=d) .tree .unsigned s (j+4+k)
      (decide_eq_true (name.free k lt)) (by change _ < d.size;omega) name.small
    change decide (mask.outside (addr (j+4+k)+0).toNat 1) = true ∧
      fetch d s.cells .lbu (.ptr (addr (j+4+k)+0)) = some (.lit ((d.text (j+4+k)).setWidth 64)) at read
    rw [eq] at read
    exact ⟨of_decide_eq_true read.1,read.2⟩
  have b : fetch d s.cells .lbu (.lit (bp w+208)) = some (.lit 64) :=
    h.holds.slots.byte (a:=bp w+208) (k:=26) (bytes:=8) (word:=0x4000000040) (n:=0)
      space.mark (by simp [metadata])
      (M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary.sameOffset w 208 26 rfl) (by decide)
  cases s with
  | mk u xs =>
    let t := u.set 13 (.lit 64)
    change Family.sites mask d Compare.pc ⟨u,xs⟩ reads = _
    unfold reads
    rw [pointerByte 13 10 args.key a,
      loadByte (r:=t) 14 11 0 64 args.ref (BitVec.add_zero _) b]
    rfl

theorem sameMark (h : Test s r w j size k) (args : MarkArgs s w j k)
    (space : Space d w) (name : SkipEnter.Validate.Text mask d (j+4) size)
    (lt : k < size) (eq : d.text (j+4+k) = 64) :
    ∃ t, Family.run mask d KA.memcmp s 4 = some (markRet,t) ∧
      Test t r w j size k ∧ t.regs.get 10 = .lit 0 ∧ t.cells = s.cells := by
  let x := left j k
  let y := right w
  let t := ByteCompare.pair (ByteCompare.frame s (x.atOffset 1) (y.atOffset 1) 0 markRet) 64 64
  have first := M0.Runtime.Reloc.Family.Queries.ByteCompare.head (h:=mask) (d:=d) s x y 1 markRet
  have step := M0.Runtime.Reloc.Family.Queries.ByteCompare.advancePair (h:=mask) (d:=d) s x y 0 markRet 64
  have finish := M0.Runtime.Reloc.Family.Queries.ByteCompare.returnsEqual
    (h:=mask) (d:=d) s (x.atOffset 1) (y.atOffset 1) markRet 64
  have seedEq : ByteCompare.frame s x y 1 markRet = s := framed args
  rw [seedEq] at first
  change Family.step mask d Compare.stepPC (ByteCompare.pair (ByteCompare.frame s x y 1 markRet) 64 64) =
    some (Compare.endPC,t) at step
  rw [seedEq] at step
  change Family.step mask d KA.memcmp s = some (Compare.pc,s) at first
  refine ⟨ByteCompare.answer t 0,?_,⟨⟨h.stack,h.iter,h.width,h.text,h.ptr,h.pos,h.holds⟩,h.split⟩,rfl,rfl⟩
  rw [Family.run,first,Option.bind_some,Family.run,bytes h args space name lt eq,Option.bind_some,
    Family.run,step,Option.bind_some,Family.run,finish]
  rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
