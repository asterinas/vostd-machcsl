import M0.Certificates.Family.Queries.FindNext.Ordinary.Store

/-! Read-only path components without a unit suffix. The same inlined
'@' search applies to all short component names in the image. -/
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

open ByteScan (Storage Loop preserve)
open SkipEnter.Validate (branch writeReg)

def basic (d : Data) (w : Window) (mask : Mask) : Bool :=
  let p := w.key.path.toNat
  let n := w.key.width.toNat
  decide (0 < n ∧ n ≤ 15 ∧ p + n ≤ 2^64) &&
    (List.range n).all (fun i => Storage.image.valid mask (p + i)) &&
    match ByteScan.search (Storage.image.text d) Loop.stem.test p n with
    | .miss _ => true
    | _ => false

structure Basic (d : Data) (w : Window) (mask : Mask) : Prop where
  positive : 0 < w.key.width.toNat
  short : w.key.width.toNat ≤ 15
  inside : w.key.path.toNat + w.key.width.toNat ≤ 2^64
  valid : ∀ k, w.key.path.toNat ≤ k → k < w.key.path.toNat + w.key.width.toNat →
    Storage.image.valid mask k = true
  plain : ∃ x, ByteScan.search (Storage.image.text d) Loop.stem.test w.key.path.toNat
    w.key.width.toNat = .miss x

theorem basic_sound (h : basic d w mask = true) : Basic d w mask := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨attrs,bytes⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨positive,short,inside⟩ := of_decide_eq_true attrs
  refine ⟨positive,short,inside,?_,?_⟩
  · intro i lo hi
    have valid := List.all_eq_true.mp bytes (i-w.key.path.toNat) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_of_le lo] at valid
  split at b
  · rename_i x hx
    exact ⟨x,hx⟩
  contradiction

structure Query (s : Model) (w : Window) (j len size : Nat) : Prop extends Inspect s w j len size where
  key : s.regs.get 26 = .lit w.key.path

private def startCode := rv_sites% KA.snapshot [rv_pc% KA.nodeFind [131],rv_pc% KA.nodeFind [133]]
private def loopCode := rv_sites% KA.snapshot [rv_pc% KA.nodeFind [133],rv_pc% KA.nodeFind [137]]

private theorem test (h : Inspect s w j len size) (key : Basic d w mask) :
    Family.step mask d (rv_pc% KA.nodeFind [131]) s =
      some (rv_pc% KA.nodeFind [133],⟨s.regs.set 26 (.lit w.key.path),s.cells⟩) := by
  cases s with
  | mk r xs =>
    have ne : w.key.width ≠ 0 := by
      intro eq
      have pos := key.positive
      rw [eq] at pos
      exact (by decide : ¬ 0 < (0:PAddr).toNat) pos
    let a := r.set 26 (.lit w.key.path)
    change Family.sites mask d (rv_pc% KA.nodeFind [131]) ⟨r,xs⟩ startCode = _
    unfold startCode
    rw [load 26 2 64 (.lit w.key.path) h.stack h.record.key.path.load,
      branch (r:=a) .BEQ 11 0 82 _ 0 (rv_pc% KA.nodeFind [162]) (rv_pc% KA.nodeFind [133])
        h.widthReg rfl]
    change some (if w.key.width == 0 then _ else _,_) = _
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl

private theorem enter (h : Query s w j len size) :
    Family.step mask d (rv_pc% KA.nodeFind [133]) s =
      some (Loop.stem.start,
        Loop.stem.frame .image s w.key.path.toNat 0 w.key.width.toNat (s.regs 15)) := by
  cases s with
  | mk r xs =>
    let a := r.set 10 (.lit 0)
    let b := a.set 12 (.lit (-w.key.width))
    let u := b.set 13 (.lit 64)
    let v := u.set 14 (.lit w.key.path)
    have eq : Loop.stem.frame .image ⟨r,xs⟩ w.key.path.toNat 0 w.key.width.toNat (r 15) =
        Model.mk v xs := by
      have same : v 15 = r 15 := rfl
      change Model.mk (((((r.set 12 (.lit (-BitVec.ofNat 64 w.key.width.toNat))).set 13 (.lit 64)).set 10
        (.lit 0)).set 14 (.lit (BitVec.ofNat 64 w.key.path.toNat))).set 15 (r 15)) xs = _
      simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
      have reorder : (((r.set 12 (.lit (-w.key.width))).set 13 (.lit 64)).set 10
          (.lit 0)).set 14 (.lit w.key.path) = v := by
        funext i
        by_cases ten : i = 10#5
        · subst i;rfl
        simp [v,u,b,a,Regs.set,ten]
      rw [reorder,preserve same]
    change Family.sites mask d (rv_pc% KA.nodeFind [133]) ⟨r,xs⟩ loopCode =
      some (Loop.stem.start,
        Loop.stem.frame .image ⟨r,xs⟩ w.key.path.toNat 0 w.key.width.toNat (r 15))
    rw [eq]
    unfold loopCode
    rw [writeReg 10 (.simple (.addi 10 0 0)) (.lit 0) (by intros;rfl),
      writeReg (r:=a) 12 (.simple (.sub 12 0 11)) (.lit (-w.key.width)) (by
        intros
        rw [Regs.core,Regs.simple,show a.get 11 = .lit w.key.width from h.widthReg,
          show a.get 0 = .lit 0 from rfl,Value.sub,show 0-w.key.width = -w.key.width from BitVec.zero_sub _]),
      writeReg 13 (.simple (.addi 13 0 64)) (.lit 64) (by intros;rfl),
      move (r:=u) 14 26 (.lit w.key.path) h.key]
    rfl

private theorem bare (h : Query s w j len size) (key : Basic d w mask) (small : d.size < 2^64) :
    ∃ t, Family.run mask d (rv_pc% KA.nodeFind [133]) s (2*w.key.width.toNat+1) =
      some (rv_pc% KA.nodeFind [142],t) ∧ Query t w j len size ∧ t.cells = s.cells := by
  obtain ⟨x,found⟩ := key.plain
  have run := ByteScan.run (h:=mask) (d:=d) (j:=w.key.path.toNat) Loop.stem .image s (s.regs 15)
    (Nat.zero_add _) key.positive w.key.width.isLt small key.inside
    (by rw [found];exact key.valid)
  dsimp only at run
  rw [found] at run
  let t := (Loop.stem.finish .image s w.key.path.toNat 0 w.key.width.toNat
    w.key.width.toNat (.miss x)).2
  refine ⟨t,?_,⟨⟨⟨h.stack,h.out,h.cur,h.device,h.start⟩,h.record,h.ptr,h.mask,h.widthReg⟩,h.key⟩,rfl⟩
  change Family.run mask d Loop.stem.start _ (2*w.key.width.toNat) = some (Loop.stem.miss,t) at run
  rw [Family.run,enter h,Option.bind_some]
  exact run

theorem query (h : Inspect s w j len size) (key : Basic d w mask) (small : d.size < 2^64) :
    ∃ t, Family.run mask d (rv_pc% KA.nodeFind [131]) s (2*w.key.width.toNat+1+1) =
      some (rv_pc% KA.nodeFind [142],t) ∧ Query t w j len size ∧ t.cells = s.cells := by
  have ready : Query ⟨s.regs.set 26 (.lit w.key.path),s.cells⟩ w j len size :=
    ⟨⟨⟨h.stack,h.out,h.cur,h.device,h.start⟩,h.record,h.ptr,h.mask,h.widthReg⟩,rfl⟩
  obtain ⟨t,path,done,cells⟩ := bare ready key small
  exact ⟨t,by rw [Family.run,test h key,Option.bind_some];exact path,done,cells⟩

end M0.Runtime.Reloc.Family.Queries.FindNext.Ordinary
