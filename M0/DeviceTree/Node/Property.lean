import M0.DeviceTree.Node.Dispatch
import M0.DeviceTree.Ascii.Frame

/-! Enter the property decoder, with a parameterised caller stack
and mutable input slice. Only the call site in find_node uses fixed offsets. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536

def arguments (r : RegMap) :=
  let r := ((r.set 10 (KA.sp - 0x32a0)).set 11 (KA.sp - 0x31b0)).set 12 (r.get 18)
  (r.set 1 ((rv_pc% KA.nodeFind [325]) - 0x1000)).set 1 (rv_pc% KA.nodeFind [327])

theorem call (c : Context) {r : RegMap} (st : Bytes) (m : Memory)
    (sp : r.get 2 = KA.sp - 0x3340) (slice : r.get 9 = KA.sp - 0x31b0) :
    program.run c.bank (rv_pc% KA.nodeFind [322]) (frame r st m) 1 =
      some (KA.nodeProperty, frame (arguments r) st m) := by
  let u := (r.set 2 (KA.sp - 0x3340)).set 9 (KA.sp - 0x31b0)
  have hu : u = r := by simp only [u, set_known r _ _ sp, set_known r _ _ slice]
  conv => lhs; rw [← hu]
  rw [one Blocks.nodeFind_at322]
  simp only [sites, Blocks.nodeFind_at322, basic, Option.getD_some, u]
  rw [core (rv_pc% KA.nodeFind [323]) 10 (KA.sp - 0x32a0),
      core (rv_pc% KA.nodeFind [324]) 11 (KA.sp - 0x31b0),
      core (rv_pc% KA.nodeFind [325]) 12 (applyWord (· + ·) 0 (r.get 18)),
      show applyWord (· + ·) 0 (r.get 18) = r.get 18 by simp [applyWord_eq]]
  change Early.run _ (frame (((u.set 10 _).set 11 _).set 12 _) st m) _ _ = _
  rw [hu]
  rfl


section
variable [win : Runtime.Stack.Window]

/-- The parser's own frame starts at `base`. These bounds allow its
nested string lookup and UTF-8 validation to allocate their frames. -/
structure Layout (base out dst : Nat) : Prop where
  aligned : base % 8 = 0
  output : out % 8 = 0
  dest : dst % 8 = 0
  low : 128 ≤ base
  beforeOut : base + 64 ≤ out
  beforeDst : base + 64 ≤ dst
  outFits : out + 32 ≤ Runtime.Stack.size
  dstFits : dst + 16 ≤ Runtime.Stack.size
  separate : out + 32 ≤ dst ∨ dst + 16 ≤ out

theorem loadSlot (c : Runtime.Stack.Context) {r : RegMap} {st : Bytes} {m : Memory}
    {pc : PAddr} {i : Site} {ops : List Site}
    (rs d : Reg) (base k : Nat) (npc v : PAddr)
    (e : r.get rs = Runtime.Stack.addr base) (a : base % 8 = 0) (ok : base+k+8 ≤ Runtime.Stack.size)
    (word : read st (base+k) 8 = v)
    (hp : pc = i.pc := by kernel_rfl)
    (ha : i.act = .load .ld d rs (BitVec.ofNat 12 k) := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl)
    (al : k % 8 = 0 := by decide)
    (imm : BitVec.signExtend 64 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k := by decide)
    (nz : (d != 0#5) = true := by decide) :
    Early.run pc (Runtime.Stack.frame r st m) (i :: ops) c.bank =
      Early.run npc (Runtime.Stack.frame (r.set d v) st m) ops c.bank := by
  have slot := Runtime.Stack.slot (base+k) (by omega) ok
  rw [Runtime.Stack.stackLoad c .ld d rs (BitVec.ofNat 12 k) (Runtime.Stack.addr (base+k)) npc (base+k)
    (by rw [effective,e,imm,Runtime.Stack.plus]) hp ha hn nz slot.valid slot.covered slot.index]
  simp only [Load.extend,Load.width,word]

def push (r : RegMap) := r.set 2 (r.get 2 - 64)

def stack (r : RegMap) (st : Bytes) (base : Nat) :=
  let st := write st (base+56) 8 (r.get 1)
  let st := write st (base+48) 8 (r.get 8)
  let st := write st (base+40) 8 (r.get 9)
  write st (base+32) 8 (r.get 18)

def lengthRegs (r : RegMap) (len : PAddr) :=
  ((push r).set 14 len).set 13 4

theorem pushed {r : RegMap} {base : Nat} (sp : r.get 2 = Runtime.Stack.addr (base+64)) :
    (push r).get 2 = Runtime.Stack.addr base := by
  change r.get 2 - 64 = _
  rw [sp, ← Runtime.Stack.plus, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show BitVec.ofNat 64 64 + (-64) = 0#64 by decide, BitVec.add_zero]

theorem save (c : Runtime.Stack.Context) {r : RegMap} {st : Bytes} (m : Memory)
    {base out dst : Nat} (layout : Layout base out dst)
    (sp : r.get 2 = Runtime.Stack.addr (base+64)) (slice : r.get 11 = Runtime.Stack.addr dst)
    {len : PAddr} (v : read st (dst+8) 8 = len)
    (enough : 4 ≤ len.toNat) :
    program.run c.bank KA.nodeProperty (Runtime.Stack.frame r st m) 1 =
      some ((rv_pc% KA.nodeProperty [8]), Runtime.Stack.frame (lengthRegs r len) (stack r st base) m) := by
  have top : applyWord (· + ·) (r.get 2) (-0x40) = r.get 2 - 64 := by
    rw [applyWord_eq, BitVec.sub_eq_add_neg]
  have := layout.beforeDst
  have := layout.dstFits
  have l : read (stack r st base) (dst+8) 8 = len := by
    simp (disch := omega) only [stack, read_away, v]
  have cond : bcond .BLTU ((lengthRegs r len).get 14) ((lengthRegs r len).get 13) = false := by
    change bcond .BLTU len 4 = false
    simp only [bcond, BitVec.ult, decide_eq_false_iff_not]
    exact Nat.not_lt.mpr enough
  rw [one Blocks.nodeProperty_at0]
  simp only [sites, Blocks.nodeProperty_at0, basic, Option.getD_some]
  rw [Runtime.Stack.core (rv_pc% KA.nodeProperty [1]) 2 (applyWord (· + ·) (r.get 2) (-0x40)), top]
  change Early.run _ (Runtime.Stack.frame (push r) _ m) _ _ = _
  rw [Ascii.saveAt c 2 1 base 56 (rv_pc% KA.nodeProperty [2]) (pushed sp) layout.aligned (by omega),
      Ascii.saveAt c 2 8 base 48 (rv_pc% KA.nodeProperty [3]) (pushed sp) layout.aligned (by omega),
      Ascii.saveAt c 2 9 base 40 (rv_pc% KA.nodeProperty [4]) (pushed sp) layout.aligned (by omega),
      Ascii.saveAt c 2 18 base 32 (rv_pc% KA.nodeProperty [5]) (pushed sp) layout.aligned (by omega)]
  change Early.run _ (Runtime.Stack.frame (push r) (stack r st base) m) _ _ = _
  rw [loadSlot c 11 14 dst 8 (rv_pc% KA.nodeProperty [6]) len (by exact slice) layout.dest (by omega) l]
  rw [Runtime.Stack.core (rv_pc% KA.nodeProperty [7]) 13 4]
  change Early.run _ (Runtime.Stack.frame (lengthRegs r len) _ m) _ _ = _
  rw [Runtime.Stack.branch .BLTU 14 13 0x17e false (rv_pc% KA.nodeProperty [8]) cond]
  rfl

def tagRegs (r : RegMap) (v len : PAddr) :=
  let r := ((lengthRegs r len).set 8 (r.get 10)).set 10 v
  let r := ((r.set 13 0).set 15 0).set 16 3
  let r := ((r.set 17 0).set 13 0).set 15 0
  let r := ((r.set 16 0x3000000).set 13 0).set 15 0x3000000
  (r.set 13 0x3000000).set 15 0x3000000

theorem checkTag (c : Runtime.Stack.Context) (r : RegMap) {st : Bytes} {m : Memory} {v : PAddr}
    {base out dst : Nat} (layout : Layout base out dst) (slice : r.get 11 = Runtime.Stack.addr dst)
    (len : PAddr) (ptr : read st dst 8 = v) (tag : Tag c.bank st m v 3) :
    program.run c.bank (rv_pc% KA.nodeProperty [8]) (Runtime.Stack.frame (lengthRegs r len) st m) 1 =
      some ((rv_pc% KA.nodeProperty [22]), Runtime.Stack.frame (tagRegs r v len) st m) := by
  have := layout.dstFits
  rw [one Blocks.nodeProperty_at8]
  simp only [sites, Blocks.nodeProperty_at8, basic, Option.getD_some]
  rw [Runtime.Stack.core (rv_pc% KA.nodeProperty [9]) 8 (applyWord (· + ·) 0 (r.get 10)),
      show applyWord (· + ·) 0 (r.get 10) = r.get 10 by simp [applyWord_eq],
      loadSlot c 11 10 dst 0 (rv_pc% KA.nodeProperty [10]) v (by exact slice) layout.dest (by omega) ptr]
  rw [Runtime.Stack.byteLoad false 13 10 1 (rv_pc% KA.nodeProperty [11]) tag.b1,
      Runtime.Stack.byteLoad false 15 10 2 (rv_pc% KA.nodeProperty [12]) tag.b2,
      Runtime.Stack.byteLoad true 16 10 3 (rv_pc% KA.nodeProperty [13]) tag.lo,
      Runtime.Stack.byteLoad false 17 10 0 (rv_pc% KA.nodeProperty [14]) tag.hi]
  rfl

def fullRegs (r : RegMap) (v len : PAddr) :=
  ((tagRegs r v len).set 13 (len-4)).set 15 8

theorem headerSize (c : Runtime.Stack.Context) (r : RegMap) (st : Bytes) (m : Memory) (v len : PAddr)
    (enough : 12 ≤ len.toNat) :
    program.run c.bank (rv_pc% KA.nodeProperty [22]) (Runtime.Stack.frame (tagRegs r v len) st m) 1 =
      some ((rv_pc% KA.nodeProperty [25]), Runtime.Stack.frame (fullRegs r v len) st m) := by
  have cond : bcond .BLTU ((fullRegs r v len).get 13) ((fullRegs r v len).get 15) = false := by
    change bcond .BLTU (len-4) 8 = false
    simp only [bcond, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub]
    change ¬ (2^64 - 4 + len.toNat)%(2^64) < 8
    omega
  rw [one Blocks.nodeProperty_at22]
  simp only [sites, Blocks.nodeProperty_at22, basic, Option.getD_some]
  rw [Runtime.Stack.core (rv_pc% KA.nodeProperty [23]) 13 (applyWord (· + ·) len (-4)),
      show applyWord (· + ·) len (-4) = len-4 by rw [applyWord_eq, BitVec.sub_eq_add_neg],
      Runtime.Stack.core (rv_pc% KA.nodeProperty [24]) 15 8]
  change Early.run _ (Runtime.Stack.frame (fullRegs r v len) _ m) _ _ = _
  rw [Runtime.Stack.branch .BLTU 13 15 0x158 false (rv_pc% KA.nodeProperty [25]) cond]
  rfl
end

end M0.Runtime.Node.Property
