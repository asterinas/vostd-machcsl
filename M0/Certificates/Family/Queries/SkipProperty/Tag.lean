import M0.Certificates.Family.Queries.SkipProperty.Push

/-! The parser checks the big-endian property tag and room for both four-byte fields. -/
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

private theorem readByte {i : Site} {tail : List Site} {pc p : PAddr}
    (op : Load) (rd : BitVec 5) (off : BitVec 12) (x : Value)
    (h : Nop.byte mask d cs op (p + off.signExtend 64) x)
    (ptr : r.get 10 = .ptr p := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .load op rd 10 off := by kernel_rfl)
    (nz : rd != 0#5 := by decide +kernel) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd x,cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by
    rw [kind,permits]
    simp only [ptr,Value.add,decide_eq_true h.1]
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,ite_eq_left nz,ptr,Value.add,h.2,bind,Option.bind]
  rfl


structure Tagged (s : Model) (sp cur : PAddr) (abi : ABI) (j len : Nat) : Prop where
  stack : s.regs.get 2 = .lit (frame sp)
  out : s.regs.get 8 = .lit (abi.out)
  ptr : s.regs.get 10 = .ptr (addr j)
  cursor : s.regs.get 11 = .lit cur
  tree : s.regs.get 12 = .lit KA.deviceTree
  left : s.regs.get 14 = .lit (addr len)
  bound : s.regs.get 19 = abi.s3

private def code := rv_sites% KA.snapshot [rv_pc% KA.nodeProperty [8],afterTag]
private def guardCode := rv_sites% KA.snapshot [afterTag,Property.Header.pc]

private theorem tag (h : Started s sp cur abi len) (pos : Position s.cells cur j len)
    (src : Source d dt) (word : Word dt mask j 3) :
    ∃ t, Family.step mask d (rv_pc% KA.nodeProperty [8]) s = some (afterTag,t) ∧
      Tagged t sp cur abi j len ∧ t.cells = s.cells := by
  cases s with
  | mk r cs =>
    obtain ⟨one,two,three,zero⟩ := SkipTail.bytesFor src cs word (by decide)
    let a := r.set 8 (.lit (abi.out))
    let u := a.set 10 (.ptr (addr j))
    let t := u |>.set 13 (.lit 0) |>.set 15 (.lit 0) |>.set 16 (.lit 3) |>.set 17 (.lit 0)
      |>.set 13 (.lit 0) |>.set 15 (.lit 0) |>.set 16 (.lit 0x03000000)
      |>.set 13 (.lit 0) |>.set 15 (.lit 0x03000000) |>.set 13 (.lit 0x03000000)
      |>.set 15 (.lit 0x03000000)
    refine ⟨⟨t,cs⟩,?_,⟨h.stack,rfl,rfl,h.cursor,h.tree,h.left,h.bound⟩,rfl⟩
    change Family.sites mask d (rv_pc% KA.nodeProperty [8]) ⟨r,cs⟩ code = _
    unfold code
    rw [SkipEnter.move (r:=r) 8 10 (.lit (abi.out)) h.out,
      SkipEnter.load (r := a) 10 11 0 (.ptr (addr j)) h.cursor pos.ptr.load,
      readByte (p := addr j) .lbu 13 1 (.lit 0) one,
      readByte (p := addr j) .lbu 15 2 (.lit 0) two,
      readByte (p := addr j) .lb 16 3 (.lit 3) three,
      readByte (p := addr j) .lbu 17 0 (.lit 0) zero]
    rfl

private theorem guardSize (h : Tagged s sp cur abi j len) (room : 12 ≤ len) (small : len < 2^64) :
    ∃ t, Family.step mask d afterTag s = some (Property.Header.pc,t) ∧
      Tagged t sp cur abi j len ∧ t.cells = s.cells := by
  have enough : bcond .BLTU (addr len + (-4)) 8 = false := by
    rw [← BitVec.sub_eq_add_neg,bcond,BitVec.ult,BitVec.toNat_sub]
    rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    exact decide_eq_false (by change ¬(2^64-4+len)%(2^64)<8; omega)
  cases s with
  | mk r cs =>
    let t := (r.set 13 (.lit (addr len + (-4)))).set 15 (.lit 8)
    have dec (pc npc : PAddr) : r.core pc npc (.simple (.addi 13 14 0xffc)) =
        Regs.write npc r 13 (some (.lit (addr len+(-4)))) := by
      rw [Regs.core,Regs.simple,show r.get 14 = .lit (addr len) from h.left]; rfl
    refine ⟨⟨t,cs⟩,?_,⟨h.stack,h.out,h.ptr,h.cursor,h.tree,h.left,h.bound⟩,rfl⟩
    change Family.sites mask d afterTag ⟨r,cs⟩ guardCode = _
    unfold guardCode
    rw [assign (.simple (.addi 13 14 0xffc)) 13 (.lit (addr len+(-4))) (dec _ _),
      assign (.simple (.addi 15 0 8)) 15 (.lit 8)]
    apply Eq.trans (b := some ((if bcond .BLTU (addr len+(-4)) 8 then (rv_pc% KA.nodeProperty [24])+344
      else Property.Header.pc),Model.mk t cs))
    · unfold t; kernel_rfl
    rw [enough]; rfl

theorem beginParse (h : Call s sp cur abi)
    (pos : Position s.cells cur j len) (area : Area d sp cur abi)
    (src : Source d dt) (word : Word dt mask j 3) (room : 12 ≤ len) (small : len < 2^64) :
    ∃ t, Family.run mask d KA.nodeProperty s 3 = some (Property.Header.pc,t) ∧
      Tagged t sp cur abi j len ∧ High s.regs t.regs ∧ t.cells = spill s.cells sp abi := by
  obtain ⟨a,f,p,eq⟩ := push (mask:=mask) h pos area room small
  obtain ⟨b,g,q,eq'⟩ := tag p (by rw [eq]; exact area.streamLive pos) src word
  obtain ⟨t,i,v,eq''⟩ := guardSize (mask:=mask) (d:=d) q room small
  have head := (High.step f (by kernel_rfl)).trans (High.step g (by kernel_rfl))
  refine ⟨t,?_,v,head.trans (High.step i (by kernel_rfl)),eq''.trans (eq'.trans eq)⟩
  rw [Family.run,f,Option.bind_some,Family.run,g,Option.bind_some,Family.run,i,Option.bind_some]
  rfl

end M0.Runtime.Reloc.Family.Queries.SkipProperty
