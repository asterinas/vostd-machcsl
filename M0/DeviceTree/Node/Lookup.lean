import M0.DeviceTree.Node.Record
import M0.DeviceTree.Node.Name
import M0.DeviceTree.Node.Stack

/-! The first four blocks of str_at_offset on an arbitrary aligned
stack. The string table and the name offset must lie within the DTB. -/

namespace M0.Runtime.Node.Name
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def index (n : Nat) := BitVec.ofNat 64 n
def saved (r : RegMap) (st : Bytes) (sp : Nat) := write st (sp-8) 8 (r.get 1)

section
variable [win : Runtime.Stack.Window]

def args (r : RegMap) (sp off : Nat) :=
  ((r.set 2 (Runtime.Stack.addr sp)).set 10 KA.deviceTree).set 11 (index off)

structure Args (r : RegMap) (sp off : Nat) : Prop where
  stack : r.get 2 = Runtime.Stack.addr sp
  tree : r.get 10 = KA.deviceTree
  offset : (r.get 11).toNat = off

theorem Args.eq {r : RegMap} {sp off : Nat} (h : Args r sp off) : args r sp off = r := by
  have idx : r.get 11 = index off := by rw [index, ← h.offset]; simp
  simp only [args, set_known r _ _ h.stack, set_known r _ _ h.tree, set_known r _ _ idx]

def pushed (r : RegMap) (sp off : Nat) := (args r sp off).set 2 (Runtime.Stack.addr (sp-32))
def loaded (r : RegMap) (sp off : Nat) (dt : File) :=
  let r := ((pushed r sp off).set 14 KA.deviceTree).set 10 (index (Fdt.word dt 12))
  let r := (r.set 15 (index (Fdt.word dt 32))).set 12 (index dt.size)
  r.set 16 (index (Fdt.word dt 32) + index (Fdt.word dt 12))

omit win in
private theorem zext (dt : File) (j : Nat) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (Fdt.word dt (4*j))) = index (Fdt.word dt (4*j)) := by
  rw [← headerWord]
  apply BitVec.eq_of_toNat_eq
  simp [index]

theorem enter (c : Runtime.Stack.Context) (r : RegMap) (st : Bytes) (m : Memory) {pa : PAddr} {dt : File}
    {sp off : Nat} (aligned : sp % 8 = 0) (low : 32 ≤ sp) (high : sp ≤ Runtime.Stack.size)
    (a : Args r sp off) (data : Record c.bank (⟨Runtime.Stack.base, Runtime.Stack.size, saved r st sp⟩ :: m) pa dt)
    (endOk : Fdt.word dt 12 + Fdt.word dt 32 ≤ dt.size) (small : dt.size < 2^64) :
    program.run c.bank KA.strAtOffset (Runtime.Stack.frame r st m) 1 =
      some ((rv_pc% KA.strAtOffset [8]), Runtime.Stack.frame (loaded r sp off dt) (saved r st sp) m) := by
  have e : effective (pushed r sp off) 2 24 = Runtime.Stack.addr (sp-8) := by
    change Runtime.Stack.addr (sp-32) + BitVec.ofNat 64 24 = _
    rw [Runtime.Stack.plus, show sp-32+24 = sp-8 by omega]
  have slot := Runtime.Stack.slot (sp-8) (by omega) (by omega)
  have z1 : BitVec.setWidth 64 (BitVec.ofNat 32 (Fdt.word dt 12)) = index (Fdt.word dt 12) :=
    zext dt 3
  have z2 : BitVec.setWidth 64 (BitVec.ofNat 32 (Fdt.word dt 32)) = index (Fdt.word dt 32) :=
    zext dt 8
  have cond : bcond .BLTU ((loaded r sp off dt).get 12) ((loaded r sp off dt).get 16) = false := by
    change bcond .BLTU (index dt.size) (index (Fdt.word dt 32) + index (Fdt.word dt 12)) = false
    simp [index, bcond, BitVec.ult]
    omega
  conv => lhs; rw [← a.eq]
  rw [one Blocks.strAtOffset_at0]
  simp only [sites, Blocks.strAtOffset_at0, basic, Option.getD_some]
  rw [Runtime.Stack.core (rv_pc% KA.strAtOffset [1]) 2 (applyWord (· + ·) (Runtime.Stack.addr sp) (-32)), applyWord_eq,
      show Runtime.Stack.addr sp + (-32) = Runtime.Stack.addr (sp-32) from Runtime.Stack.minus low]
  change Early.run _ (Runtime.Stack.frame (pushed r sp off) _ m) _ _ = _
  rw [Runtime.Stack.stackStore c .sd 2 1 24 (Runtime.Stack.addr (sp-8)) (rv_pc% KA.strAtOffset [2]) (sp-8) e
        (hl := slot.valid) (hc := slot.covered) (ho := slot.index),
      Runtime.Stack.core (rv_pc% KA.strAtOffset [3]) 14 KA.deviceTree]
  change Early.run _ (Runtime.Stack.frame _ (saved r st sp) m) _ _ = _
  rw [fieldLoad .lwu 10 10 28 (rv_pc% KA.strAtOffset [4]) data.start,
      fieldLoad .lwu 15 14 48 (rv_pc% KA.strAtOffset [5]) data.bytes,
      fieldLoad .ld 12 14 8 (rv_pc% KA.strAtOffset [6]) data.size]
  simp only [Load.extend, Load.width, z1, z2]
  rw [Runtime.Stack.core (rv_pc% KA.strAtOffset [7]) 16
        (applyWord (· + ·) (index (Fdt.word dt 32)) (index (Fdt.word dt 12))), applyWord_eq]
  change Early.run _ (Runtime.Stack.frame (loaded r sp off dt) _ m) _ _ = _
  rw [Runtime.Stack.branch .BLTU 12 16 0x62 false (rv_pc% KA.strAtOffset [8]) cond]
  rfl

def offsetRegs (r : RegMap) (sp off : Nat) (dt : File) :=
  (loaded r sp off dt).set 17 (index off)

theorem checkOffset (c : Runtime.Stack.Context) (r : RegMap) (st : Bytes) (m : Memory)
    (sp off : Nat) (dt : File) (inside : off < Fdt.word dt 32) :
    program.run c.bank (rv_pc% KA.strAtOffset [8]) (Runtime.Stack.frame (loaded r sp off dt) st m) 2 =
      some ((rv_pc% KA.strAtOffset [11]), Runtime.Stack.frame (offsetRegs r sp off dt) st m) := by
  have size : Fdt.word dt 32 < 2^64 := by
    rw [← show (Rust.Fdt.word (Dtb.byte dt) 8).toNat = Fdt.word dt 32 from headerWord _ 8]
    omega
  have h : bcond .BLTU ((offsetRegs r sp off dt).get 15) ((offsetRegs r sp off dt).get 11) = false := by
    change bcond .BLTU (index (Fdt.word dt 32)) (index off) = false
    simp [index, bcond, BitVec.ult]
    omega
  have j : program.run c.bank (rv_pc% KA.strAtOffset [8]) (Runtime.Stack.frame (loaded r sp off dt) st m) 1 =
      some ((rv_pc% KA.strAtOffset [10]), Runtime.Stack.frame (offsetRegs r sp off dt) st m) := by
    rw [one Blocks.strAtOffset_at8]
    simp only [sites, Blocks.strAtOffset_at8, basic, Option.getD_some]
    rw [Runtime.Stack.core (rv_pc% KA.strAtOffset [9]) 17 (applyWord (· + ·) 0 (index off)),
        show applyWord (· + ·) 0 (index off) = index off by simp [applyWord_eq]]
    change Early.run _ (Runtime.Stack.frame (offsetRegs r sp off dt) _ m) _ _ = _
    rw [Runtime.Stack.branch .BLTU 15 11 0x6e false (rv_pc% KA.strAtOffset [10]) h]
    rfl
  refine Program.chain (n := 1) j ?_
  have cond : bcond .BEQ ((offsetRegs r sp off dt).get 17) ((offsetRegs r sp off dt).get 15) = false := by
    change bcond .BEQ (index off) (index (Fdt.word dt 32)) = false
    simp only [bcond, beq_eq_false_iff_ne]
    intro he
    have ht := congrArg BitVec.toNat he
    simp [index] at ht
    omega
  rw [one Blocks.strAtOffset_at10]
  simp only [sites, Blocks.strAtOffset_at10, basic, Option.getD_some]
  rw [Runtime.Stack.branch .BEQ 17 15 0x20 false (rv_pc% KA.strAtOffset [11]) cond]
  rfl

def startRegs (r : RegMap) (sp off : Nat) (pa : PAddr) (dt : File) :=
  let r := ((offsetRegs r sp off dt).set 12 0).set 11 (Rust.linearVA pa)
  let r := (r.set 10 (index (Fdt.word dt 12) + index off)).set 11 (location pa (Fdt.word dt 12 + off))
  (r.set 10 (count (Fdt.word dt 32 - off))).set 13 (location pa (Fdt.word dt 12 + off))

theorem startLoop (c : Runtime.Stack.Context) (r : RegMap) (st : Bytes) (m : Memory)
    (sp off : Nat) {pa : PAddr} {dt : File} (inside : off < Fdt.word dt 32)
    (data : Record c.bank (⟨Runtime.Stack.base, Runtime.Stack.size, st⟩ :: m) pa dt) :
    program.run c.bank (rv_pc% KA.strAtOffset [11]) (Runtime.Stack.frame (offsetRegs r sp off dt) st m) 1 =
      some (loop, Runtime.Stack.frame (startRegs r sp off pa dt) st m) := by
  have base : Rust.linearVA pa + (index (Fdt.word dt 12) + index off) =
      location pa (Fdt.word dt 12 + off) := by
    rw [location, BitVec.ofNat_add]
    rfl
  have neg : index off - index (Fdt.word dt 32) = count (Fdt.word dt 32 - off) := by
    have small : off < 2^64 := by
      have sz : Fdt.word dt 32 < 2^64 := by
        rw [← show (Rust.Fdt.word (Dtb.byte dt) 8).toNat = Fdt.word dt 32 from headerWord _ 8]
        omega
      omega
    rw [count, ← BitVec.ofNat_sub_ofNat_of_le _ _ small (Nat.le_of_lt inside), BitVec.neg_sub,
      BitVec.add_comm, ← BitVec.sub_eq_add_neg]
    rfl
  rw [one Blocks.strAtOffset_at11]
  simp only [sites, Blocks.strAtOffset_at11, basic, Option.getD_some]
  rw [Runtime.Stack.core (rv_pc% KA.strAtOffset [12]) 12 0,
      fieldLoad .ld 11 14 0 (rv_pc% KA.strAtOffset [13]) data.base]
  simp only [Load.extend]
  rw [Runtime.Stack.core (rv_pc% KA.strAtOffset [14]) 10
        (applyWord (· + ·) (index (Fdt.word dt 12)) (index off)), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.strAtOffset [15]) 11
        (applyWord (· + ·) (Rust.linearVA pa) (index (Fdt.word dt 12) + index off)),
      applyWord_eq, base,
      Runtime.Stack.core (rv_pc% KA.strAtOffset [16]) 10 (applyWord (· - ·) (index off) (index (Fdt.word dt 32))),
      applyWord_eq, neg,
      Runtime.Stack.core (rv_pc% KA.strAtOffset [17]) 13 (applyWord (· + ·) 0 (location pa (Fdt.word dt 12 + off))),
      show applyWord (· + ·) 0 (location pa (Fdt.word dt 12 + off)) =
        location pa (Fdt.word dt 12 + off) by simp [applyWord_eq]]
  rfl

theorem lookup (c : Runtime.Stack.Context) (r : RegMap) (st : Bytes) (m : Memory) {pa : PAddr} {dt : File}
    {sp off : Nat} (aligned : sp % 8 = 0) (low : 32 ≤ sp) (high : sp ≤ Runtime.Stack.size)
    (a : Args r sp off) (data : Record c.bank (⟨Runtime.Stack.base, Runtime.Stack.size, saved r st sp⟩ :: m) pa dt)
    (endOk : Fdt.word dt 12 + Fdt.word dt 32 ≤ dt.size) (small : dt.size < 2^64)
    (inside : off < Fdt.word dt 32) :
    program.run c.bank KA.strAtOffset (Runtime.Stack.frame r st m) 4 =
      some (loop, Runtime.Stack.frame (startRegs r sp off pa dt) (saved r st sp) m) :=
  Program.chain (enter c r st m aligned low high a data endOk small)
    (Program.chain (checkOffset c r (saved r st sp) m sp off dt inside)
      (startLoop c r (saved r st sp) m sp off inside data))
end

end M0.Runtime.Node.Name
