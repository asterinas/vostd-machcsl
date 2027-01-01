import M0.Certificates.Family.Queries.SkipProperty.Descriptor

/-! Compute the key slice, walk it to NUL and transfer control to the UTF-8 checker. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipProperty
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Frame Writable storeStep saved)
open SkipReturn (Slot assign)
open SkipEnter (Position)
open SkipEnter.Properties (Input Live Protected resume Parse)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s t : Model} {cs xs ys zs : Cells} {sp cur a : PAddr} {r : Regs}
  {j k len stop limit : Nat} {key : Fdt.Name} {v : Value} {abi : ABI}

open M0.Runtime.Node.Name (loop found)

private def setupCode := rv_sites% KA.snapshot [setup,loop]
private def callCode := rv_sites% KA.snapshot [found,validName]

private theorem prepare (h : Offsets s sp abi dt j) (x : s.regs.get 17 = .lit (addr (index dt j)))
    (desc : Descriptor d dt) (within : index dt j < Fdt.word dt 32) :
    ∃ t, Family.step mask d setup s = some (loop,Property.Name.frame t (start dt j) 0
      (budget dt j) (.lit KA.deviceTree)) ∧ Preserved t abi dt j ∧
        t.regs.get 2 = .lit (str sp) ∧ t.regs.get 11 = .ptr (addr (start dt j)) ∧ High s.regs t.regs ∧ t.cells = s.cells := by
  cases s with
  | mk r cs =>
    let a := r.set 12 (.lit 0)
    let b := a.set 11 (.ptr 0)
    let c := b.set 10 (.lit (addr (start dt j)))
    let e := c.set 11 (.ptr (addr (start dt j)))
    let f := e.set 10 (.lit (Node.Name.count (budget dt j)))
    let t := f.set 13 (.ptr (addr (start dt j)))
    have plus (pc npc : PAddr) : b.core pc npc (.simple (.add 10 10 17)) =
        Regs.write npc b 10 (some (.lit (addr (start dt j)))) := by
      rw [Regs.core,Regs.simple,show b.get 10 = .lit (addr (Fdt.word dt 12)) from h.beginAt,
        show b.get 17 = .lit (addr (index dt j)) from x,Value.add]
      unfold start addr; rw [BitVec.ofNat_add]
    have ptr (pc npc : PAddr) : c.core pc npc (.simple (.add 11 11 10)) =
        Regs.write npc c 11 (some (.ptr (addr (start dt j)))) := by
      rw [Regs.core,Regs.simple,show c.get 10 = .lit (addr (start dt j)) from rfl,
        show c.get 11 = .ptr 0 from rfl,Value.add,show (0:PAddr) + addr (start dt j) = _ from BitVec.zero_add _]
    have sub (pc npc : PAddr) : e.core pc npc (.simple (.sub 10 17 15)) =
        Regs.write npc e 10 (some (.lit (Node.Name.count (budget dt j)))) := by
      rw [Regs.core,Regs.simple,show e.get 17 = .lit (addr (index dt j)) from x,
        show e.get 15 = .lit (addr (Fdt.word dt 32)) from h.bytes,Value.sub]
      have diff : addr (Fdt.word dt 32) = addr (budget dt j) + addr (index dt j) := by
        unfold budget addr
        rw [←BitVec.ofNat_add,Nat.sub_add_cancel (Nat.le_of_lt within)]
      rw [diff]
      have minus (a b : PAddr) : a - (b+a) = -b := by bv_decide
      rw [minus]
      rfl
    refine ⟨⟨t,cs⟩,?_,⟨h.result,h.len,h.payload,h.bound⟩,h.stack,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    have same : Property.Name.frame ⟨t,cs⟩ (start dt j) 0 (budget dt j) (.lit KA.deviceTree) =
        ⟨t,cs⟩ := by
      change Model.mk (t |>.set 10 (.lit (Node.Name.count (budget dt j))) |>.set 12 (.lit 0)
        |>.set 13 (.ptr (addr (start dt j))) |>.set 14 (.lit KA.deviceTree)) cs = _
      rw [clearSet (show t.get 10 = .lit (Node.Name.count (budget dt j)) from rfl),
        clearSet (show t.get 12 = .lit 0 from rfl),
        clearSet (show t.get 13 = .ptr (addr (start dt j)) from rfl),
        clearSet (show t.get 14 = .lit KA.deviceTree from h.tree)]
    rw [same]
    change Family.sites mask d setup ⟨r,cs⟩ setupCode = _
    unfold setupCode
    rw [assign (.simple (.addi 12 0 0)) 12 (.lit 0),
      SkipEnter.load (r:=a) 11 14 0 (.ptr 0) h.tree (desc.text _),
      assign (.simple (.add 10 10 17)) 10 (.lit (addr (start dt j))) (plus _ _),
      assign (.simple (.add 11 11 10)) 11 (.ptr (addr (start dt j))) (ptr _ _),
      assign (.simple (.sub 10 17 15)) 10 (.lit (Node.Name.count (budget dt j))) (sub _ _),
      SkipEnter.move (r:=f) 13 11 (.ptr (addr (start dt j))) rfl]
    rfl

private theorem callUtf (h : Preserved s abi dt j)
    (stack : s.regs.get 2 = .lit (str sp)) (name : s.regs.get 11 = .ptr (addr (start dt j)))
    (left : s.regs.get 12 = .lit (Node.Name.count len)) :
    ∃ t, Family.step mask d found s = some (KA.fromUtf8,t) ∧ Preserved t abi dt j ∧
      SkipEnter.Validate.Args t (str sp) (str sp) validName (start dt j) len ∧
      High s.regs t.regs ∧ t.cells = s.cells := by
  cases s with
  | mk r cs =>
    let a := r.set 12 (.lit (addr len))
    let t := ((a.set 10 (.lit (str sp))).set 1 (.lit ((rv_pc% KA.strAtOffset [31])+0x5000))).set 1 (.lit validName)
    have neg (pc npc : PAddr) : r.core pc npc (.simple (.sub 12 0 12)) =
        Regs.write npc r 12 (some (.lit (addr len))) := by
      rw [Regs.core,Regs.simple,show r.get 0 = .lit 0 from rfl,
        show r.get 12 = .lit (Node.Name.count len) from left,Value.sub,Node.Name.count,BitVec.sub_eq_add_neg,
        BitVec.neg_neg,show (0:PAddr) + BitVec.ofNat 64 len = _ from BitVec.zero_add _]
      rfl
    refine ⟨⟨t,cs⟩,?_,⟨h.result,h.len,h.payload,h.bound⟩,⟨rfl,stack,rfl,name,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    change Family.sites mask d found ⟨r,cs⟩ callCode = _
    unfold callCode
    rw [assign (.simple (.sub 12 0 12)) 12 (.lit (addr len)) (neg _ _),
      SkipEnter.move (r:=a) 10 2 (.lit (str sp)) stack]
    rfl

omit [Stack.Window] in
theorem Record.within (item : Record dt mask limit j stop key) :
    start dt j + budget dt j ≤ dt.size := by
  unfold start budget
  have := item.strings
  have := item.inTable
  omega

theorem scan (h : AtString s sp abi dt j) (src : Source d dt) (desc : Descriptor d dt)
    (area : Area d sp cur abi) (item : Record dt mask limit j stop key) :
    ∃ n t, Family.run mask d KA.strAtOffset s n = some (KA.fromUtf8,t) ∧ Preserved t abi dt j ∧
      SkipEnter.Validate.Args t (str sp) (str sp) validName (start dt j) key.length ∧
      High s.regs t.regs ∧ t.cells = pushed s.cells sp := by
  obtain ⟨u,f,h,x,headRegs,eq⟩ := lookup h src desc area item
  obtain ⟨v,g,kept,stack,name,prep,eq'⟩ := prepare (mask:=mask) h x desc item.inTable
  have bound := item.within
  have small := src.small
  have path := Property.Name.run (h:=mask) src.text src.size src.small v (.lit KA.deviceTree)
    (used:=0) (total:=budget dt j) (Nat.zero_add _) (by omega) bound item.keyAt (by
      intro i lo hi
      have byte := Mask.sub item.span (j:=i-start dt j) (by omega)
      rwa [Nat.add_sub_of_le lo] at byte)
  rw [Nat.zero_add] at path
  let w := Property.Name.frame v (start dt j+key.length) key.length (budget dt j) (.lit 0)
  have keep : Preserved w abi dt j := ⟨kept.result,kept.len,kept.payload,kept.bound⟩
  obtain ⟨t,i,out,args,call,eq''⟩ := callUtf (mask:=mask) (d:=d) (len:=key.length) keep stack name rfl
  have keptRegs : High u.regs w.regs :=
    prep.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have stable := (headRegs.trans keptRegs).trans call
  refine ⟨3+(1+((2*key.length+1)+1)),t,?_,out,args,stable,eq''.trans (eq'.trans eq)⟩
  rw [run_split,f,Option.bind_some,run_split]
  have first : Family.run mask d setup u 1 = some (loop,Property.Name.frame v (start dt j) 0
      (budget dt j) (.lit KA.deviceTree)) := by rw [Family.run,g,Option.bind_some]; rfl
  rw [first,Option.bind_some,run_split,path,Option.bind_some]
  change Family.run mask d found w 1 = _
  rw [Family.run,i,Option.bind_some]; rfl

end M0.Runtime.Reloc.Family.Queries.SkipProperty
