import M0.Certificates.Family.Queries.FindNext.Ordinary.Locate

/-! The inlined byte scan for node names of at most fifteen bytes. The
first occurrence of '@' determines the final comparison length. -/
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

open ByteScan (Loop Result search preserve)
open SkipEnter.Validate (branch writeReg)

private def direct := rv_pc% KA.splitNext [37]
private def enter := rv_pc% KA.splitNext [38]
private def firstCode := rv_sites% KA.snapshot [direct,enter]
private def enterCode := rv_sites% KA.snapshot [enter,rv_pc% KA.splitNext [40]]

private theorem nonempty (h : Seeking s r w j size) (pos : 0 < size) (small : size < 2^64) :
    Family.step mask d direct s = some (enter,s) := by
  have ne : addr size ≠ 0 := by
    intro eq
    have n := natEq small
    rw [eq] at n
    change 0 = size at n
    omega
  cases s with
  | mk u xs =>
    change Family.sites mask d direct ⟨u,xs⟩ firstCode = _
    unfold firstCode
    rw [branch .BEQ 23 22 108 (addr size) 0 (rv_pc% KA.splitNext [73]) enter h.right h.pos]
    change some (if addr size == 0 then _ else _,_) = _
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl

private theorem setup (h : Seeking s r w j size) :
    ∃ t, Family.step mask d enter s = some (rv_pc% KA.splitNext [40],t) ∧
      PatternByte t r w j size ∧ t.cells = s.cells ∧
      (Loop.split 64).frame .tree t (j+4) 0 size (t.regs 13) = t := by
  cases s with
  | mk u xs =>
    let a := u.set 10 (.lit 0)
    let v := a.set 12 (.lit (-addr size))
    have neg : a.get 24 = .lit (-addr size) := h.negative
    have zero : a.get 22 = .lit 0 := h.pos
    refine ⟨⟨v,xs⟩,?_,⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,h.pos,h.right⟩,
      h.width,h.text,h.delimiter,h.negative,h.limit⟩,rfl,?_⟩
    · change Family.sites mask d enter ⟨u,xs⟩ enterCode = _
      unfold enterCode
      rw [writeReg 10 (.simple (.addi 10 0 0)) (.lit 0) (by intros;rfl),
        writeReg 12 (.simple (.add 12 24 22)) (.lit (-addr size)) (r:=a) (by
          intros;rw [Regs.core,Regs.simple,neg,zero,Value.add,show -addr size+0 = -addr size from BitVec.add_zero _])]
      rfl
    change Model.mk (((((v.set 12 (.lit (-addr size))).set 19 (.lit 64)).set 10
      (.lit 0)).set 11 (.ptr (addr (j+4)))).set 13 (v 13)) xs = _
    rw [preserve (show v 12 = .lit (-addr size) from rfl),preserve (show v 19 = _ from h.delimiter),
      preserve (show v 10 = .lit 0 from rfl),preserve (show v 11 = _ from h.name),preserve rfl]

private theorem loop (h : PatternByte s r w j size) (pos : 0 < size)
    (text : SkipEnter.Validate.Text mask d (j+4) size)
    (ready : (Loop.split 64).frame .tree s (j+4) 0 size (s.regs 13) = s) :
    ∃ n t, Family.run mask d (rv_pc% KA.splitNext [40]) s n =
        some (atMarker (marker d j size),t) ∧
      Located t r w j size (marker d j size) ∧ t.cells = s.cells := by
  have inside := text.inside
  have small := text.small
  let res := search d.text (Loop.split 64).test (j+4) size
  have enough : res.bytes size ≤ size := by
    cases eq : res with
    | miss x => exact Nat.le_refl _
    | hit i x =>
      have pos : marker d j size = some i := by
        change position res = _
        rw [eq];rfl
      exact (marked pos).1
  have run := ByteScan.run (h:=mask) (d:=d) (j:=j+4) (Loop.split 64) .tree s (s.regs 13)
    (Nat.zero_add _) pos (by omega) text.small text.inside
    (by
      intro i lo hi
      change i < j+4+res.bytes size at hi
      apply decide_eq_true
      have ok := text.free (i-(j+4)) (by omega)
      rwa [Nat.add_sub_of_le lo] at ok)
  dsimp only at run
  rw [ready] at run
  change Family.run mask d (rv_pc% KA.splitNext [40]) s (res.blocks size) =
    some ((Loop.split 64).finish .tree s (j+4) 0 size size res) at run
  change ∃ n t, Family.run mask d _ s n = some (atMarker (position res),t) ∧
    Located t r w j size (position res) ∧ _
  cases eq : res with
  | miss x =>
    rw [eq] at run
    let u := ((Loop.split 64).finish .tree s (j+4) 0 size size (.miss x)).2
    have back : Family.step mask d (rv_pc% KA.splitNext [45]) u =
        some (rv_pc% KA.splitNext [73],u) := by
      exact (show ∀ a : Model, Family.step mask d (rv_pc% KA.splitNext [45]) a =
        some (rv_pc% KA.splitNext [73],a) from by intro; kernel_rfl) u
    refine ⟨(Result.miss x).blocks size+1,u,?_,⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,
      h.pos,h.right⟩,h.width,h.text,rfl,h.negative,h.limit⟩,by intro i e;contradiction⟩,rfl⟩
    rw [run_split,run,Option.bind_some]
    change Family.run mask d (rv_pc% KA.splitNext [45]) u 1 = _
    rw [Family.run,back];rfl
  | hit i x =>
    rw [eq] at run
    let u := ((Loop.split 64).finish .tree s (j+4) 0 size size (.hit i x)).2
    let t := Model.mk (u.regs.set 11 (.lit (addr i))) u.cells
    have back : Family.step mask d (rv_pc% KA.splitNext [52]) u =
        some (rv_pc% KA.splitNext [53],t) := by
      let code := rv_sites% KA.snapshot [rv_pc% KA.splitNext [52],rv_pc% KA.splitNext [53]]
      have idx : u.regs.get 10 = .lit (-addr i) := by
        change Value.lit (-addr (0 + i)) = _
        rw [Nat.zero_add]
      change Family.sites mask d (rv_pc% KA.splitNext [52]) ⟨u.regs,u.cells⟩ code = _
      unfold code
      rw [writeReg 11 (.simple (.sub 11 0 10)) (.lit (addr i)) (r:=u.regs) (by
        intros;rw [Regs.core,Regs.simple,idx,show u.regs.get 0 = .lit 0 from rfl,Value.sub,
          show (0:PAddr)- -addr i = addr i from (BitVec.zero_sub _).trans BitVec.neg_neg])]
      rfl
    refine ⟨(Result.hit i x).blocks size+1,t,?_,⟨⟨⟨⟨h.stack,h.iter,h.frame,h.kept⟩,h.ptr,h.left,
      h.pos,h.right⟩,h.width,h.text,rfl,h.negative,h.limit⟩,by intro k e;cases e;rfl⟩,rfl⟩
    rw [run_split,run,Option.bind_some]
    change Family.run mask d (rv_pc% KA.splitNext [52]) u 1 = _
    rw [Family.run,back];rfl

theorem short (h : Seeking s r w j size) (pos : 0 < size) (small : size ≤ 15)
    (text : SkipEnter.Validate.Text mask d (j+4) size) :
    ∃ n t, Family.run mask d (dispatch size) s n = some (atMarker (marker d j size),t) ∧
      Located t r w j size (marker d j size) ∧ t.cells = s.cells := by
  obtain ⟨u,pre,ready,cs,eq⟩ := setup (mask:=mask) (d:=d) h
  obtain ⟨n,t,path,out,kept⟩ := loop ready pos text eq
  refine ⟨n+1+1,t,?_,out,kept.trans cs⟩
  rw [dispatch,ite_eq_right (by omega)]
  change Family.run mask d direct s _ = _
  rw [Family.run,nonempty h pos (by omega),Option.bind_some,Family.run,pre,Option.bind_some]
  exact path

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
