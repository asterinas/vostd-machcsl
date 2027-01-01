import M0.Certificates.Family.Queries.FindNext.Ordinary.Conditions
import M0.Certificates.Family.Queries.FindNext.Outcome

/-! The only symbolic template for an ordinary sibling ends before reading
its name. Both the address and remaining length are independent axes. -/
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

variable {x : Template} {params : Params}

def afterPtr (w : Window) : Arg := .ptr (w.position.shift 4)
def remaining (w : Window) : Arg := .lit ((⟨.remaining,addr w.room⟩ : Pattern.Word).shift (-4))

structure Prologue (x : Template) : Prop extends Template.Suspended x where
  space : Space (staticData x) x.frame
  pc : x.final.pc = firstPC
  cur : x.final.state.regs.get 9 = .literal x.frame.cursor
  key : x.final.state.regs.get 10 = .literal x.frame.key.path
  keySize : x.final.state.regs.get 11 = .literal x.frame.key.width
  index : x.final.state.regs.get 12 = .literal 0
  start : x.final.state.regs.get 13 = afterPtr x.frame
  iter : x.final.state.regs.get 14 = afterPtr x.frame
  device : x.final.state.regs.get 18 = .literal KA.deviceTree
  ptr : x.final.state.regs.get 21 = x.frame.ptr
  left : x.final.state.regs.get 23 = x.frame.left
  pad : x.final.state.regs.get 25 = .literal 0
  first : x.final.state.regs.get 26 = remaining x.frame
  second : x.final.state.regs.get 27 = remaining x.frame
  original : x.word (bp x.frame+48) x.frame.left

omit [Stack.Window] in
private theorem dynamic (q : Pattern.ISA.Snapshot) (p : Params) {rd : BitVec 5} {a : Arg}
    (hit : q.state.regs.get rd = a) (eq : a.eval p = v) :
    (q.state.eval p).regs.get rd = v := by
  simp only [Pattern.State.eval,Pattern.Bank.get_eval,hit,eq]

omit [Stack.Window] in
private theorem after_eq (ptr : w.ptr.eval params = .ptr (addr j)) :
    (afterPtr w).eval params = .ptr (addr (j+4)) := by
  simp only [Window.ptr,Arg.eval,Value.ptr.injEq] at ptr
  rw [afterPtr,Arg.eval,Pattern.Word.shift_eval,ptr,SkipTail.add4]

omit [Stack.Window] in
private theorem residual_eq (left : w.left.eval params = .lit (addr len)) (room : 4 ≤ len) :
    (remaining w).eval params = .lit (addr (len-4)) := by
  simp only [Window.left,Arg.eval,Value.lit.injEq] at left
  rw [remaining,Arg.eval,Pattern.Word.shift_eval,left]
  exact congrArg Value.lit (by simpa only [Nat.sub_add_cancel room] using SkipTail.cancel4 (len-4))

theorem Prologue.startAt (code : Prologue x) (ptr : x.frame.ptr.eval params = .ptr (addr j))
    (left : x.frame.left.eval params = .lit (addr len)) (room : 4 ≤ len) :
    Start (x.final.state.eval params) x.frame j len := by
  have slot := Template.slotAt params code.original
  rw [left] at slot
  have rest := residual_eq left room
  have pos := after_eq ptr
  exact ⟨⟨⟨Template.reg _ params code.stack,Template.reg _ params code.out,
    Template.reg _ params code.cur,Template.reg _ params code.device,dynamic _ params code.ptr ptr⟩,
    dynamic _ params code.left left,Template.reg _ params code.pad,dynamic _ params code.first rest,
    dynamic _ params code.second rest,slot⟩,
    Template.reg _ params code.key,Template.reg _ params code.keySize,Template.reg _ params code.index,
    dynamic _ params code.start pos,dynamic _ params code.iter pos⟩

def accepts (x : Template) (mask : Mask) (img : Image) (dt : File) (j limit : Nat) : Bool :=
  x.applies mask img dt j limit && checks x.frame (machine x img dt true) dt mask j limit

private theorem room (ok : checks w d dt mask j limit = true) : 4 ≤ limit-j := by
  unfold checks at ok
  split at ok <;> try contradiction
  have ⟨_,_,lt,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  unfold SkipReturn.body at lt
  omega

theorem Prologue.reject (code : Prologue x) (hit : accepts x mask img dt j limit = true) (reserve : Bool) :
    Rejected mask (comparison img dt reserve) x.frame.stack x.frame.cursor x.frame.out x.frame.key j limit := by
  obtain ⟨pre,ok⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨p,ptr,left,path,pending⟩ := code.toSuspended.enter pre reserve
  have args := code.startAt ptr left (room ok)
  have sep : Separate (seed x.frame.stack x.frame.cursor x.frame.out x.frame.key j limit).cells := by
    simp [seed,Separate,Cell.disjoint]
    exact .inl (by simpa using code.space.ordered)
  have clean := sep.advance path
  change Separate (x.final.state.eval p).cells at clean
  obtain ⟨n,t,body,out,keep⟩ := compareChecked ok code.space args clean reserve
  have advance : Family.advance mask (machine x img dt reserve) (x.final.cut p) n =
      some (Cut.freeze KA.skipNode t) := by
    rw [Pattern.ISA.Snapshot.cut,Family.advance,Cut.thaw]
    change Option.map _ (Family.run mask _ x.final.pc (x.final.state.eval p) n) = _
    rw [code.pc,body];rfl
  refine Rejected.ofCall (d:=comparison img dt reserve) (maskCombine path advance) rfl ?_ ?_
  rw [Cut.thaw]
  exact out.call pending keep
  rw [Cut.thaw]
  unfold savedSlice value
  rw [(keep 4 _ (Template.slotAt p code.parentPtr)).known,
    (keep 11 _ (Template.slotAt p code.parentSize)).known]
  rfl

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
