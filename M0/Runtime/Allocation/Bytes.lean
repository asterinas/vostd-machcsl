import M0.Layout.PcRel
import M0.Runtime.Allocation.Count

/-! Checked rounding of the AP pointer table and argument passing to
the actual early allocator in the linked copy_bsp_for_ap. -/

namespace M0.Runtime.Allocation
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Blocks

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

variable {b : BootConfig} {r : RegMap} {m : Memory}

theorem Plan.shift {allowHigh : Bool} (p : Plan b allowHigh) : apCount b <<< 3 = left b 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, p.count_eq, Nat.shiftLeft_eq, Nat.mul_comm]
  rfl

theorem Plan.roundBytes {allowHigh : Bool} (p : Plan b allowHigh) :
    (left b 0 + 0x7ff + 0x7f9) &&& mask = tableSize b := by
  have maskBits (x : PAddr) : x &&& mask = (x >>> 12) <<< 12 :=
    (BitVec.shiftLeft_ushiftRight (x := x) (n := 12)).symm
  have := p.count
  apply BitVec.eq_of_toNat_eq
  rw [maskBits, p.bytes_eq]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, left, tableBytes,
    Processors.Request.bytesFor, show (0x7ff : PAddr).toNat = 2047 by rfl,
    show (0x7f9 : PAddr).toNat = 2041 by rfl]
  omega

def roundedRegs (r : RegMap) (bytes mid top size : PAddr) :=
  let s := ((r.set 21 bytes).set 10 mid).set 11 0xffffffffffffe000
  let t := ((s.set 10 top).set 12 mask).set 11 0xffffffffffffe003
  (t.set 18 size).set 11 0x7ffffffffffff001

def sized (b : BootConfig) (r : RegMap) :=
  roundedRegs r (left b 0) (left b 0 + 0x7ff) (left b 0 + 0x7ff + 0x7f9) (tableSize b)

theorem rounded {allowHigh : Bool} (p : Plan b allowHigh) (n : r.get 8 = apCount b) (m : Memory) :
    program.step b.ram (rv_pc% KA.copyBsp [19]) ⟨r,m⟩ =
      some ((rv_pc% KA.copyBsp [28]),⟨sized b r,m⟩) := by
  have eq : program.step b.ram (rv_pc% KA.copyBsp [19]) ⟨r,m⟩ =
      let bytes := withWord (r.get 8) (fun x => x <<< 3)
      let mid := applyWord (· + ·) bytes 0x7ff
      let top := applyWord (· + ·) mid 0x7f9
      let size := applyWord (· &&& ·) top mask
      (Act.run (rv_pc% KA.copyBsp [27]) (rv_pc% KA.copyBsp [28])
        ⟨roundedRegs r bytes mid top size,m⟩
        (.core (.simple (.branch .BGEU 18 11 M0.Processors.Request.hugeOffset))) b.ram).bind (suffixRun copyBsp_at19 9 b.ram) := by
    kernel_rfl
  have ok : MachCSL.bcond .BGEU ((sized b r).get 18) ((sized b r).get 11) = false := by
    change (!(tableSize b).ult 0x7ffffffffffff001) = false
    rw [Bool.not_eq_false', BitVec.ult_iff_toNat_lt,p.bytes_eq]
    exact Nat.lt_of_le_of_lt p.tableBound.2.1 (by decide)
  simp only [applyWord_eq,withWord_eq,n,p.shift,p.roundBytes] at eq
  unfold sized at ok
  rw [eq, branch (pc := (rv_pc% KA.copyBsp [27])) (k := M0.Processors.Request.hugeOffset) ok]
  rfl

def called (r : RegMap) :=
  let s := ((r.set 10 4096).set 11 (r.get 18)).set 19 4096
  (s.set 1 (PcRel.upper (rv_pc% KA.copyBsp [31]) KA.earlyAlloc)).set 1 tableLink

theorem callTable (bank : RamBank) (r : RegMap) (m : Memory) :
    program.step bank (rv_pc% KA.copyBsp [28]) ⟨r,m⟩ = some (KA.earlyAlloc,⟨called r,m⟩) := by
  have eq : program.step bank (rv_pc% KA.copyBsp [28]) ⟨r,m⟩ =
      let s := ((r.set 10 4096).set 11 (applyWord (· + ·) 0#64 (r.get 18))).set 19 4096
      some (KA.earlyAlloc,⟨(s.set 1 (PcRel.upper (rv_pc% KA.copyBsp [31]) KA.earlyAlloc)).set 1 tableLink,m⟩) := by
    kernel_rfl
  simp only [applyWord_eq,BitVec.zero_add] at eq
  exact eq

theorem enter {allowHigh : Bool} (p : Plan b allowHigh) (multi : 1 < b.harts) (sp : r.get 2 = KernelInit.linked.second)
    (ha : (r.get 10).toNat = b.harts) (stack : Stack m) :
    ∃ t : State, program.run b.ram KA.copyBsp ⟨r,m⟩ 5 = some (KA.earlyAlloc,t) ∧
      TableArgs b t.regs ∧ t.regs.get 3 = r.get 3 ∧ Writes m t.mem framePA 80 ∧ Stack.Restores r t.mem := by
  obtain ⟨mem,head,w,slots⟩ := count p sp ha stack
  rw [show requestPC b = (rv_pc% KA.copyBsp [13]) from ite_eq_right (Nat.ne_of_gt multi)] at head
  let t := counted b r
  let u := sized b (sizeLimit t)
  refine ⟨⟨called u,mem⟩,?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,w,slots⟩
  refine first head (first (high p (r := t) rfl mem) ?_)
  refine first (limitCount p (r := t) rfl mem) (first (rounded p (r := sizeLimit t) rfl mem) ?_)
  exact first (k := 0) (callTable _ _ _) rfl

end M0.Runtime.Allocation
