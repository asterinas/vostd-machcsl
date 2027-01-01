import M0.Certificates.Family.Queries.SkipProperty.Header

/-! Read the Fdt descriptor and discharge the bounds checks on the complete strings block and the key offset. -/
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

private theorem wordLoad {i : Site} {tail : List Site} {pc a : PAddr}
    (rd rs : BitVec 5) (off : BitVec 12) (v : Value)
    (base : r.get rs = .lit a) (read : fetch d cs .lwu (.lit (a+off.signExtend 64)) = some v)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .load .lwu rd rs off := by kernel_rfl)
    (nz : rd != 0#5 := by decide +kernel) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd v,cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by rw [kind,permits,base]; rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,ite_eq_left nz,base,Value.add,read,bind,Option.bind]
  rfl


def guard := rv_pc% KA.strAtOffset [8]
def check := rv_pc% KA.strAtOffset [10]
def setup := rv_pc% KA.strAtOffset [11]

private def readCode := rv_sites% KA.snapshot [KA.strAtOffset,guard]
private def guardCode := rv_sites% KA.snapshot [guard,check]
private def checkCode := rv_sites% KA.snapshot [check,setup]

structure Offsets (s : Model) (sp : PAddr) (abi : ABI) (dt : File) (j : Nat) : Prop extends Preserved s abi dt j where
  stack : s.regs.get 2 = .lit (str sp)
  beginAt : s.regs.get 10 = .lit (addr (Fdt.word dt 12))
  name : s.regs.get 11 = .lit (addr (index dt j))
  tree : s.regs.get 14 = .lit KA.deviceTree
  bytes : s.regs.get 15 = .lit (addr (Fdt.word dt 32))

private theorem descriptor (h : AtString s sp abi dt j) (src : Source d dt) (desc : Descriptor d dt)
    (area : Area d sp cur abi) (room : Fdt.word dt 12 + Fdt.word dt 32 ≤ dt.size) :
    ∃ t, Family.step mask d KA.strAtOffset s = some (guard,t) ∧
      Offsets t sp abi dt j ∧ t.cells = pushed s.cells sp := by
  let endPos := addr (Fdt.word dt 32 + Fdt.word dt 12)
  have small := src.small
  have enough : bcond .BLTU (addr dt.size) endPos = false := by
    unfold endPos
    rw [bcond,BitVec.ult,num small,num (by omega)]
    exact decide_eq_false (by omega)
  cases s with
  | mk r cs =>
    let a := r.set 2 (.lit (str sp))
    let b := a.set 14 (.lit KA.deviceTree)
    let c := b.set 10 (.lit (addr (Fdt.word dt 12)))
    let e := c.set 15 (.lit (addr (Fdt.word dt 32)))
    let f := e.set 12 (.lit (addr dt.size))
    let t := f.set 16 (.lit endPos)
    have dec (pc npc : PAddr) : r.core pc npc (.simple (.addi 2 2 0xfe0)) =
        Regs.write npc r 2 (some (.lit (str sp))) := by
      rw [Regs.core,Regs.simple,show r.get 2 = .lit (frame sp) from h.stack]; rfl
    have plus (pc npc : PAddr) : f.core pc npc (.simple (.add 16 15 10)) =
        Regs.write npc f 16 (some (.lit endPos)) := by
      rw [Regs.core,Regs.simple,show f.get 15 = .lit (addr (Fdt.word dt 32)) from rfl,
        show f.get 10 = .lit (addr (Fdt.word dt 12)) from rfl,Value.add]
      unfold endPos addr
      rw [BitVec.ofNat_add]
    refine ⟨⟨t,pushed cs sp⟩,?_,⟨⟨h.result,h.len,h.payload,h.bound⟩,rfl,rfl,h.name,rfl,rfl⟩,rfl⟩
    change Family.sites mask d KA.strAtOffset ⟨r,cs⟩ readCode = _
    unfold readCode
    rw [assign (.simple (.addi 2 2 0xfe0)) 2 (.lit (str sp)) (dec _ _),
      storeStep (r:=a) .sd 2 1 24 (.lit commit) area.link (by rfl) h.ra,
      SkipEnter.move (r:=a) 14 10 (.lit KA.deviceTree) h.tree,
      wordLoad (r:=b) 10 10 28 (.lit (addr (Fdt.word dt 12))) h.tree (desc.beginAt _),
      wordLoad (r:=c) 15 14 48 (.lit (addr (Fdt.word dt 32))) (a:=KA.deviceTree) rfl (desc.bytes _),
      SkipEnter.load (r:=e) 12 14 8 (.lit (addr dt.size)) (a:=KA.deviceTree) rfl (desc.size _),
      assign (.simple (.add 16 15 10)) 16 (.lit endPos) (plus _ _)]
    apply Eq.trans (b := some ((if bcond .BLTU (addr dt.size) endPos then
      (rv_pc% KA.strAtOffset [7])+98 else guard),Model.mk t (pushed cs sp)))
    · unfold t f e c b a; kernel_rfl
    rw [enough]; rfl

theorem lookup (h : AtString s sp abi dt j) (src : Source d dt) (desc : Descriptor d dt)
    (area : Area d sp cur abi) (item : Record dt mask limit j stop key) :
    ∃ t, Family.run mask d KA.strAtOffset s 3 = some (setup,t) ∧
      Offsets t sp abi dt j ∧ t.regs.get 17 = .lit (addr (index dt j)) ∧ High s.regs t.regs ∧
      t.cells = pushed s.cells sp := by
  obtain ⟨u,f,ok,eq⟩ := descriptor (mask:=mask) h src desc area item.strings
  have within := item.inTable
  have small := src.small
  have room := item.strings
  have enough : bcond .BLTU (addr (Fdt.word dt 32)) (addr (index dt j)) = false := by
    rw [bcond,BitVec.ult,num (by omega),num (by omega)]
    exact decide_eq_false (by omega)
  have ne : bcond .BEQ (addr (index dt j)) (addr (Fdt.word dt 32)) = false := by
    have diff : addr (index dt j) ≠ addr (Fdt.word dt 32) := by
      intro e; have := congrArg BitVec.toNat e; rw [num (by omega),num (by omega)] at this; omega
    simp [bcond,diff]
  cases u with
  | mk r cs =>
    let t := r.set 17 (.lit (addr (index dt j)))
    refine ⟨⟨t,cs⟩,?_,⟨⟨ok.result,ok.len,ok.payload,ok.bound⟩,ok.stack,ok.beginAt,ok.name,ok.tree,ok.bytes⟩,rfl,
      (High.step f (by kernel_rfl)).trans ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,eq⟩
    have g : Family.step mask d guard ⟨r,cs⟩ = some (check,⟨t,cs⟩) := by
      change Family.sites mask d guard ⟨r,cs⟩ guardCode = _
      unfold guardCode
      rw [SkipEnter.move (r:=r) 17 11 (.lit (addr (index dt j))) ok.name]
      have b : t.get 15#5 = .lit (addr (Fdt.word dt 32)) := ok.bytes
      have c : t.get 11#5 = .lit (addr (index dt j)) := ok.name
      change Family.sites mask d (rv_pc% KA.strAtOffset [9]) ⟨t,cs⟩
        (rv_sites% KA.snapshot [rv_pc% KA.strAtOffset [9],check]) = _
      rw [Family.sites,ite_eq_left (by exact ⟨rfl,rfl⟩)]
      simp only [site,act,Regs.core,Regs.simple]
      rw [b,c]
      change some ((if bcond .BLTU (addr (Fdt.word dt 32)) (addr (index dt j)) then
        (rv_pc% KA.strAtOffset [9])+110 else check),Model.mk t cs) = _
      rw [enough]; rfl
    have i : Family.step mask d check ⟨t,cs⟩ = some (setup,⟨t,cs⟩) := by
      change Family.sites mask d check ⟨t,cs⟩ checkCode = _
      unfold checkCode
      have b : t.get 15#5 = .lit (addr (Fdt.word dt 32)) := ok.bytes
      have c : t.get 17#5 = .lit (addr (index dt j)) := rfl
      rw [Family.sites,ite_eq_left (by exact ⟨rfl,rfl⟩)]
      simp only [site,act,Regs.core,Regs.simple]
      rw [b,c]
      change some ((if bcond .BEQ (addr (index dt j)) (addr (Fdt.word dt 32)) then check+32 else setup),Model.mk t cs) = _
      rw [ne]; rfl
    rw [Family.run,f,Option.bind_some,Family.run,g,Option.bind_some,Family.run,i,Option.bind_some]
    rfl

end M0.Runtime.Reloc.Family.Queries.SkipProperty
