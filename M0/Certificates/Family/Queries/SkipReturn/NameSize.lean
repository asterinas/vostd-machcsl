import M0.Certificates.Family.Queries.SkipReturn.NameSpec
import M0.Certificates.Family.Queries.SkipEnter.Steps
import M0.DeviceTree.Node.Offset

/-! Validate the UTF-8 discriminant and compute the aligned cursor increment. -/
namespace M0.Runtime.Reloc.Family.Queries.SkipReturn
open MachCSL M0.Early M0.Bare M0.Mapped SkipTail
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

variable [Stack.Window] {mask : Mask} {d : Data} {dt : File}
  {s : Model} {r : Regs} {cs : Cells} {p n sp cur : PAddr} {j len k stop limit : Nat}

variable {caller : Value} {size : Nat}

open private M0.Runtime.Node.Property.clearLow from M0.DeviceTree.Node.Offset

omit [Stack.Window] in
/-- The Rust length excludes NUL. The machine rounds the length down,
then adds a whole word even when the name length is a multiple of four. -/
theorem nameWidth (small : size < 2^64) :
    (addr size &&& (-4)) + 4 = addr (Fdt.align4 (size+1)) := by
  have low : addr size &&& (-4) = addr (size / 4 * 4) := by
    change (addr size &&& (0xfffffffffffffffc : PAddr)) = _
    rw [M0.Runtime.Node.Property.clearLow]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,addr,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
    rfl
  rw [low,add4,show size / 4 * 4 + 4 = Fdt.align4 (size+1) by unfold Fdt.align4; omega]

theorem assign {i : Site} {tail : List Site} {pc : PAddr} {r : Regs}
    (op : Action) (rd : BitVec 5) (v : Value)
    (evalOp : r.core i.pc (i.row.npc i.pc) op = Regs.write (i.row.npc i.pc) r rd (some v) := by kernel_rfl)
    (hp : pc = i.pc := by kernel_rfl)
    (kind : i.act = .core op := by kernel_rfl)
    (nz : rd ≠ 0 := by decide +kernel) :
    Family.sites mask d pc ⟨r,cs⟩ (i::tail) =
      Family.sites mask d (i.row.npc i.pc) ⟨r.set rd v,cs⟩ tail := by
  have free : permits mask ⟨r,cs⟩ i.act = true := by rw [kind]; rfl
  rw [Family.sites,ite_eq_left ⟨hp,free⟩,kind]
  simp only [act,evalOp,Regs.write,ite_eq_left nz,Option.bind_some,Value.force_eq,Option.map_some]

private def checkCode := rv_sites% KA.snapshot [utfReturn,takeSize]
private def widthCode := rv_sites% KA.snapshot [takeSize,rv_pc% KA.skipNode [65]]

private theorem valid (h : NameInput s sp cur caller j len size) :
    Family.step mask d utfReturn s = some (takeSize,⟨s.regs.set 10 (.lit 0),s.cells⟩) := by
  cases s with
  | mk r cs =>
    change Family.sites mask d utfReturn ⟨r,cs⟩ checkCode = _
    unfold checkCode
    rw [SkipEnter.load 10 2 8 (.lit 0) h.stack h.success.load]
    rfl

def sized (r : Regs) (size : Nat) :=
  let a := (r.set 10 (.lit 0)).set 10 (.lit (addr size))
  (a.set 10 (.lit (addr size &&& (-4)))).set 10 (.lit (addr (Fdt.align4 (size+1))))

private theorem width (h : NameInput s sp cur caller j len size)
    (room : Fdt.align4 (size+1) ≤ len) (small : len < 2^64) :
    Family.step mask d takeSize ⟨s.regs.set 10 (.lit 0),s.cells⟩ =
      some (spend,⟨sized s.regs size,s.cells⟩) := by
  have enough : bcond .BGEU (addr len) (addr (Fdt.align4 (size+1))) = true := by
    simp only [bcond,Bool.not_eq_true',BitVec.ult,addr,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt room small)]
    exact decide_eq_false (Nat.not_lt.mpr room)
  have sz : size < 2^64 := by unfold Fdt.align4 at room; omega
  cases s with
  | mk r cs =>
    let a := r.set 10 (.lit 0)
    let b := (a.set 10 (.lit (addr size))).set 10 (.lit (addr size &&& (-4)))
    let t := sized r size
    have left : t.get 19 = .lit (addr len) := h.left
    change Family.sites mask d takeSize ⟨a,cs⟩ widthCode = _
    unfold widthCode
    rw [SkipEnter.load (r := a) 10 2 24 (.lit (addr size)) h.stack h.width.load,
      assign (.andi 10 10 0xffc) 10 (.lit (addr size &&& (-4))),
      assign (.simple (.addi 10 10 4)) 10 (.lit ((addr size &&& (-4))+4))]
    let last := rv_sites% KA.snapshot [rv_pc% KA.skipNode [64],rv_pc% KA.skipNode [65]]
    change Family.sites mask d (rv_pc% KA.skipNode [64])
      ⟨b.set 10 (.lit ((addr size &&& (-4))+4)),cs⟩ last = _
    rw [nameWidth sz]
    unfold last
    rw [Family.sites,ite_eq_left ⟨by kernel_rfl,by kernel_rfl⟩]
    change (act d (rv_pc% KA.skipNode [64]) (rv_pc% KA.skipNode [65]) ⟨t,cs⟩
      (.core (.simple (.branch .BGEU 19 10 8)))).bind _ = _
    simp only [act,Regs.core,Regs.simple,left]
    change some ((if bcond .BGEU (addr len) (addr (Fdt.align4 (size+1))) then spend
      else (rv_pc% KA.skipNode [65])),Model.mk t cs) = _
    rw [enough]; rfl

theorem nameSize (h : NameInput s sp cur caller j len size)
    (room : Fdt.align4 (size+1) ≤ len) (small : len < 2^64) :
    Family.run mask d utfReturn s 2 = some (spend,⟨sized s.regs size,s.cells⟩) := by
  rw [Family.run,valid h,Option.bind_some,Family.run,width h room small,
    Option.bind_some,Family.run]

end M0.Runtime.Reloc.Family.Queries.SkipReturn
