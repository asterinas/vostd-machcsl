import M0.Certificates.Family.Queries.FindNext.Ordinary.Mismatch

/-! After a name mismatch the reader restores the original BEGIN_NODE
position and remaining length before transferring control to skip_current_node. -/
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

private def code := rv_sites% KA.snapshot [rewind,rv_pc% KA.nodeFind [236]]

structure Restored (s : Model) (w : Window) (j limit : Nat) : Prop where
  entry : SkipEnter.Function.Input s w.stack w.cursor FindTail.miss j limit
  device : s.regs.get 11 = .lit KA.deviceTree
  out : s.regs.get 8 = .lit w.out

theorem restore (h : Live s w j) (area : Area d w)
    (len : Slot s.cells (bp w+48) (.lit (addr (limit-j)))) :
    ∃ t, Family.step mask d rewind s = some (KA.skipNode,t) ∧
      Restored t w j limit ∧ Kept w s.cells t.cells := by
  cases s with
  | mk r xs =>
    let a := r.set 10 (.lit (addr (limit-j)))
    let b := a.set 10 (.lit w.cursor)
    let c := b.set 11 (.lit KA.deviceTree)
    let t := (c.set 1 (.lit (rv_pc% KA.nodeFind [234]))).set 1 (.lit FindTail.miss)
    let ys := (Cell.mk (offset (w.cursor+0)) 8 (.ptr (addr j))).put xs
    let zs := (Cell.mk (offset (w.cursor+8)) 8 (.lit (addr (limit-j)))).put ys
    have first : Retains w 0 xs ys := (Retains.refl _ _ _).past (Nat.le_refl _)
    have last : Retains w 0 xs zs := first.past (by have := area.ordered;omega)
    have pos := first.atSlot area 48 len
    have cur : r.get 9 = .lit w.cursor := h.cur
    have nextCur : a.get 9 = .lit w.cursor := h.cur
    refine ⟨⟨t,zs⟩,?_,⟨⟨h.stack,rfl,rfl,
      ⟨apart (writeWord area.ptr) (.inr area.ordered),writeWord area.left⟩⟩,rfl,h.out⟩,last.kept area⟩
    change Family.sites mask d rewind ⟨r,xs⟩ code = _
    unfold code
    rw [storeStep .sd 9 21 0 (.ptr (addr j)) area.ptr (va (k:=0) cur) h.start]
    erw [load 10 2 48 (.lit (addr (limit-j))) h.stack pos.load]
    rw [storeStep .sd 9 10 8 (.lit (addr (limit-j))) area.left (va (k:=8) nextCur) rfl,
      move (r:=a) 10 9 (.lit w.cursor) h.cur,
      move (r:=b) 11 18 (.lit KA.deviceTree) h.device]
    rfl

private theorem slotValue {i : Fin 13} {out : PAddr}
    (live : SkipReturn.Search.Live xs w.stack w.cursor out i) :
    Slot xs (slot w.stack i) (value xs w.stack i) := by
  obtain ⟨a,b,known,_⟩ := live
  obtain ⟨v,m⟩ := Option.isSome_iff_exists.mp known
  exact ⟨a,b,by unfold value;rw [m];rfl⟩

theorem Restored.call {q : SkipReturn.Caller} (h : Restored s w j limit)
    (old : Pending d xs w.stack w.cursor w.out q w.key) (keep : Kept w xs s.cells) :
    FindNext.Called d s w.stack w.cursor w.out w.key j limit := by
  have saves (i : Fin 13) := keep i _ (slotValue (w:=w) (old.live i))
  have eq (i : Fin 13) : value s.cells w.stack i = value xs w.stack i := by
    unfold value
    rw [(saves i).known];rfl
  refine ⟨h.entry,h.device,⟨⟨rfl,h.out,old.writable,old.separate,?_,
    (eq 0).trans old.link,(eq 1).trans old.base,(eq 2).trans old.cursor,
    (eq 5).trans old.count,(eq 6).trans old.child⟩,
    ⟨(eq 3).trans old.device,(eq 7).trans old.path,(eq 9).trans old.width⟩⟩⟩
  intro i
  obtain ⟨a,b,_,more⟩ := old.live i
  exact ⟨a,b,Option.isSome_iff_exists.mpr ⟨_,(saves i).known⟩,more⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
