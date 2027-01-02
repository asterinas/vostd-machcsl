import M0.Certificates.Family.Queries.SkipFeature.Lookup.Padding

/-! Build the exact NodeProperty::parse call from the loop invariant.
The parser returns the borrowed name and payload slices and the advanced
cursor. Its frame cannot overlap the saved descriptor or the stop flag. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
open MachCSL LeanRV64D M0.Early M0.Bare M0.Mapped
open SkipTail (addr Source Word Writable)
open SkipReturn (Slot)
open SkipEnter (Position)
open SkipEnter.Properties (Items)

set_option maxHeartbeats 5600000
set_option maxRecDepth 65536

variable {f : Frame} {img : Image} {dt : File} {mask : Mask} {d : Data}
  {s t u : Model} {r : Regs} {cs ys : Cells} {a b pc pf : PAddr} {v : Value}
  {j limit stop len n k : Nat} {key : Fdt.Name} {q : Option Nat}

open SkipEnter (load move)
open SkipEnter.Validate (writeReg branch)

def sizePC := rv_pc% KA.cpuProperty [67]
def comparePC := rv_pc% KA.cpuProperty [69]
def choosePC (f : Frame) (len : Nat) := if addr len = f.width then comparePC else nextPC

structure Field (f : Frame) (s : Model) (dt : File) (j len : Nat) : Prop where
  name : Slot s.cells (f.out+0) (.ptr (addr (SkipProperty.start dt j)))
  width : Slot s.cells (f.out+8) (.lit (addr len))
  value : Slot s.cells (f.out+16) (.ptr (addr (j+12)))
  size : Slot s.cells (f.out+24) (.lit (addr (SkipProperty.size dt j)))

private def code := rv_sites% KA.initSnapshot [parsePC,returnPC]
private def nameCode := rv_sites% KA.initSnapshot [returnPC,sizePC]
private def sizeCode := rv_sites% KA.initSnapshot [sizePC,comparePC]

private theorem call (h : Input f s j len) (valid : f.valid mask) :
    ∃ t, Family.step mask d parsePC s = some (KA.nodeProperty,t) ∧
      SkipProperty.Call t f.sp f.sp (f.abi s) ∧ t.cells = s.cells ∧ High s.regs t.regs := by
  cases s with
  | mk r cs =>
    let a := r.set 12 (.lit KA.deviceTree)
    let b := a.set 10 (.lit f.out)
    let e := b.set 11 (.lit f.sp)
    let g := (e.set 1 (.lit ((rv_pc% KA.cpuProperty [63])+(-0x2000)))).set 1 (.lit returnPC)
    have add (pc npc : PAddr) : a.core pc npc (.simple (.addi 10 2 80)) =
        Regs.write npc a 10 (some (.lit f.out)) := by
      rw [Regs.core,Regs.simple,show a.get 2 = .lit f.sp from h.stack,Value.add,valid.2.1]
      rfl
    refine ⟨⟨g,cs⟩,?_,?_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    · change Family.sites mask d parsePC ⟨r,cs⟩ code = _
      unfold code
      rw [load (r:=r) 12 2 32 (.lit KA.deviceTree) h.stack h.saved.tree.load,
        writeReg (r:=a) 10 (.simple (.addi 10 2 80)) (.lit f.out) add,
        move (r:=b) 11 2 (.lit f.sp) h.stack]
      rfl
    rw [Frame.abi,Reader.abi,Cut.thaw]
    exact ⟨⟨h.stack,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

private theorem read (h : Input f s j (limit-j)) (valid : f.valid mask)
    (small : dt.size < 2^32) (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (record : SkipProperty.Record dt mask limit j stop key) :
    ∃ n t, Family.run mask (f.data img dt) parsePC s n = some (returnPC,t) ∧
      Input f t stop (limit-stop) ∧ Field f t dt j key.length := by
  obtain ⟨u,enter,args,cs,high⟩ := call (d:=f.data img dt) h valid
  obtain ⟨scratch,area⟩ := f.storage (img:=img) (dt:=dt) valid s
  have pos : Position u.cells f.sp j (limit-j) := by rw [cs]; exact h.pos
  obtain ⟨n,t,path,out,cursor,fields,kept,_⟩ := SkipProperty.parse (d:=f.data img dt)
    ⟨rfl,rfl,by omega⟩ ro (f.region.descriptor _ _) area scratch.buffer record args pos
  have body : Family.run mask (f.data img dt) parsePC s (n+1) = some (returnPC,t) := by
    rw [Family.run,enter,Option.bind_some]
    rw [show (f.abi s).ra = returnPC from rfl,Ascii.jump_eq (by decide +kernel)] at path
    exact path
  rw [Frame.abi,Reader.abi,Cut.thaw] at out
  exact ⟨n+1,t,body,⟨⟨out.stack,out.s0.trans h.dst,out.s1.trans h.width,out.s2.trans h.path,
      h.high.trans (high.trans kept)⟩,h.saved.run valid body,cursor⟩,
    ⟨fields.name,fields.width,fields.value,fields.bytes⟩⟩

private theorem useName (h : Input f s stop n) (valid : f.valid mask)
    (field : Field f s dt j len) (bound : SkipProperty.start dt j < 2^32) :
    ∃ t, Family.step mask d returnPC s = some (sizePC,t) ∧ Live f t ∧
      t.regs.get 19 = .ptr (addr (SkipProperty.start dt j)) ∧ t.cells = s.cells := by
  cases s with
  | mk r cs =>
    let p := addr (SkipProperty.start dt j)
    let a := r.set 19 (.ptr p)
    have off : f.sp+80 = f.out+0 := valid.2.1.symm.trans (BitVec.add_zero _).symm
    have name : Slot cs (f.sp+80) (.ptr p) := by rw [off]; exact field.name
    have size : p.toNat < 2^32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) bound
    refine ⟨⟨a,cs⟩,?_,⟨h.stack,h.dst,h.width,h.path,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,rfl,rfl⟩
    change Family.sites mask d returnPC ⟨r,cs⟩ nameCode = _
    unfold nameCode
    rw [load (r:=r) 19 2 80 (.ptr p) h.stack name.load]
    have nonzero : Value.test .BEQ (a.get 19) (a.get 0) = some false := by
      change Value.test .BEQ (.ptr p) (.lit 0) = _
      rw [Value.test,ite_eq_left ⟨size,rfl⟩]
    rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
    change (act d (rv_pc% KA.cpuProperty [66]) sizePC ⟨a,cs⟩
      (.core (.simple (.branch .BEQ 19 0 40)))).bind _ = _
    rw [act,Regs.core,Regs.simple,ite_eq_left (by decide +kernel),nonzero]
    rfl

private theorem useWidth (h : Live f s) (valid : f.valid mask)
    (width : Slot s.cells (f.out+8) (.lit (addr len))) (p : PAddr)
    (ptr : s.regs.get 19 = .ptr p) :
    ∃ t, Family.step mask d sizePC s = some (choosePC f len,t) ∧ Live f t ∧
      t.regs.get 19 = .ptr p ∧ t.cells = s.cells := by
  cases s with
  | mk r cs =>
    let a := r.set 10 (.lit (addr len))
    have off : f.out+8 = f.sp+88 := by rw [valid.2.1,BitVec.add_assoc]; rfl
    rw [off] at width
    refine ⟨⟨a,cs⟩,?_,⟨h.stack,h.dst,h.width,h.path,h.high.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩,ptr,rfl⟩
    change Family.sites mask d sizePC ⟨r,cs⟩ sizeCode = _
    unfold sizeCode
    rw [load (r:=r) 10 2 88 (.lit (addr len)) h.stack width.load,
      branch (r:=a) .BNE 10 9 22 (addr len) f.width nextPC comparePC rfl h.width]
    by_cases eq : addr len = f.width <;> simp [choosePC,bcond,eq]

theorem parse (h : Input f s j (limit-j)) (valid : f.valid mask)
    (small : dt.size < 2^32) (ro : SkipReturn.MaskLiteral (Feature.data img dt))
    (record : SkipProperty.Record dt mask limit j stop key) :
    ∃ n t, Family.run mask (f.data img dt) parsePC s n = some (choosePC f key.length,t) ∧
      Input f t stop (limit-stop) ∧ Found f t dt j := by
  have bound : SkipProperty.start dt j < 2^32 := by
    unfold SkipProperty.start
    have := record.strings
    have := record.inTable
    omega
  obtain ⟨n,u,path,input,fields⟩ := read h valid small ro record
  obtain ⟨v,name,live,ptr,cs⟩ := useName (d:=f.data img dt) input valid fields bound
  obtain ⟨t,width,ok,s3,cs'⟩ := useWidth (d:=f.data img dt) live valid
    (by rw [cs]; exact fields.width) _ ptr
  have same := cs'.trans cs
  refine ⟨n+2,t,?_,⟨ok,?_,?_⟩,⟨s3,?_,?_⟩⟩
  · rw [run_split,path,Option.bind_some,Family.run,name,Option.bind_some,Family.run,width]
    rfl
  · rw [same]; exact input.saved
  · rw [same]; exact input.pos
  · rw [same]; exact fields.value
  rw [same]; exact fields.size

end M0.Runtime.Reloc.Family.Queries.SkipFeature.Lookup
