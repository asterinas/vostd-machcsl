import M0.DeviceTree.Ascii.Setup
import M0.DeviceTree.Node.Utf8

/-! Stack slots for the twelve callee-saved registers and the three
words of the caller's Result buffer. -/

namespace M0.Runtime.Ascii
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Runtime.Stack
open M0.Runtime.Node (one sites blob read_write read_other)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32768

variable [w : Stack.Window]

def spill (r : RegMap) (st : Bytes) (base : Nat) : Bytes :=
  let st := write st (base+88) 8 (r.get 8)
  let st := write st (base+80) 8 (r.get 9)
  let st := write st (base+72) 8 (r.get 18)
  let st := write st (base+64) 8 (r.get 19)
  let st := write st (base+56) 8 (r.get 20)
  let st := write st (base+48) 8 (r.get 21)
  let st := write st (base+40) 8 (r.get 22)
  let st := write st (base+32) 8 (r.get 23)
  let st := write st (base+24) 8 (r.get 24)
  let st := write st (base+16) 8 (r.get 25)
  let st := write st (base+8) 8 (r.get 26)
  write st (base+0) 8 (r.get 27)

def body (st : Bytes) (out : Nat) (p : PAddr) (n : Nat) :=
  write (write st (out+8) 8 p) (out+16) 8 (idx n)

def packet (r : RegMap) (st : Bytes) (sp out : Nat) (p : PAddr) (n : Nat) :=
  write (body (spill r st (sp-96)) out p n) out 8 0

def pushed (r : RegMap) (sp : Nat) := r.set 2 (Stack.addr (sp-96))

variable {bank : RamBank} {r : RegMap} {m : Memory} {st : Bytes} {p : PAddr} {n sp out : Nat}
    {i : Site} {ops : List Site} {pc : PAddr}

theorem saveAt (c : Context) (rs rt : Reg) (base k : Nat) (npc : PAddr)
    (e : r.get rs = Stack.addr base) (a : base % 8 = 0) (ok : base+k+8 ≤ Stack.size)
    (hp : pc = i.pc := by kernel_rfl)
    (ha : i.act = .store .sd rs rt (BitVec.ofNat 12 k) := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl)
    (al : k % 8 = 0 := by decide)
    (imm : BitVec.signExtend 64 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k := by decide) :
    Early.run pc (frame r st m) (i :: ops) c.bank =
      Early.run npc (frame r (write st (base+k) 8 (r.get rt)) m) ops c.bank := by
  have slot := Stack.slot (base+k) (by omega) ok
  exact stackStore c .sd rs rt _ (Stack.addr (base+k)) npc (base+k)
    (by rw [effective,e,imm,Stack.plus]) hp ha hn slot.valid slot.covered slot.index

theorem restoreAt (c : Context) (d : Reg) (base k : Nat) (npc v : PAddr)
    (e : r.get 2 = Stack.addr base) (a : base % 8 = 0) (ok : base+k+8 ≤ Stack.size)
    (word : read st (base+k) 8 = v)
    (hp : pc = i.pc := by kernel_rfl)
    (ha : i.act = .load .ld d 2 (BitVec.ofNat 12 k) := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl)
    (al : k % 8 = 0 := by decide)
    (imm : BitVec.signExtend 64 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k := by decide)
    (nz : (d != 0#5) = true := by decide) :
    Early.run pc (frame r st m) (i :: ops) c.bank =
      Early.run npc (frame (r.set d v) st m) ops c.bank := by
  have slot := Stack.slot (base+k) (by omega) ok
  rw [stackLoad c .ld d 2 (BitVec.ofNat 12 k) (Stack.addr (base+k)) npc (base+k)
    (by rw [effective,e,imm,Stack.plus]) hp ha hn nz slot.valid slot.covered slot.index]
  simp only [Load.extend,Load.width,word]

theorem slots (a : Call r sp out p n) (st : Bytes) :
    read (packet r st sp out p n) ((sp-96)+88) 8 = r.get 8 ∧
    read (packet r st sp out p n) ((sp-96)+80) 8 = r.get 9 ∧
    read (packet r st sp out p n) ((sp-96)+72) 8 = r.get 18 ∧
    read (packet r st sp out p n) ((sp-96)+64) 8 = r.get 19 ∧
    read (packet r st sp out p n) ((sp-96)+56) 8 = r.get 20 ∧
    read (packet r st sp out p n) ((sp-96)+48) 8 = r.get 21 ∧
    read (packet r st sp out p n) ((sp-96)+40) 8 = r.get 22 ∧
    read (packet r st sp out p n) ((sp-96)+32) 8 = r.get 23 ∧
    read (packet r st sp out p n) ((sp-96)+24) 8 = r.get 24 ∧
    read (packet r st sp out p n) ((sp-96)+16) 8 = r.get 25 ∧
    read (packet r st sp out p n) ((sp-96)+8) 8 = r.get 26 ∧
    read (packet r st sp out p n) ((sp-96)+0) 8 = r.get 27 := by
  have := a.low
  have := a.before
  simp (disch := omega) only [packet,body,spill,read_other,read_write,and_self]

omit w in
theorem fields (r : RegMap) (st : Bytes) (sp out : Nat) (p : PAddr) (n : Nat) :
    read (packet r st sp out p n) out 8 = 0 ∧
    read (packet r st sp out p n) (out+8) 8 = p ∧
    read (packet r st sp out p n) (out+16) 8 = idx n := by
  simp (disch := omega) only [packet,body,read_other,read_write,and_self]

theorem kept (a : Call r sp out p n) (st : Bytes) (j : Nat)
    (h : j+96 < sp ∨ sp ≤ j) (k : j < out ∨ out+24 ≤ j) :
    packet r st sp out p n j = st j := by
  have := a.low
  rw [packet,body,spill]
  repeat' rw [write,ite_eq_right (by omega)]

omit w in
theorem save (c : Node.Context) (rs rt : Reg) (base k : Nat) (npc : PAddr)
    (e : r.get rs = Node.Stack.addr base) (a : base % 8 = 0) (ok : base+k+8 ≤ initStackSize)
    (hp : pc = i.pc := by kernel_rfl)
    (ha : i.act = .store .sd rs rt (BitVec.ofNat 12 k) := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl)
    (al : k % 8 = 0 := by decide)
    (imm : BitVec.signExtend 64 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k := by decide) :
    Early.run pc (Node.frame r st m) (i :: ops) c.bank =
      Early.run npc (Node.frame r (write st (base+k) 8 (r.get rt)) m) ops c.bank :=
  saveAt (w := Stack.Window.initial) c.window rs rt base k npc e a ok hp ha hn al imm

omit w in
theorem restore (c : Node.Context) (d : Reg) (base k : Nat) (npc v : PAddr)
    (e : r.get 2 = Node.Stack.addr base) (a : base % 8 = 0) (ok : base+k+8 ≤ initStackSize)
    (word : read st (base+k) 8 = v)
    (hp : pc = i.pc := by kernel_rfl)
    (ha : i.act = .load .ld d 2 (BitVec.ofNat 12 k) := by kernel_rfl)
    (hn : i.row.npc i.pc = npc := by kernel_rfl)
    (al : k % 8 = 0 := by decide)
    (imm : BitVec.signExtend 64 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k := by decide)
    (nz : (d != 0#5) = true := by decide) :
    Early.run pc (Node.frame r st m) (i :: ops) c.bank =
      Early.run npc (Node.frame (r.set d v) st m) ops c.bank :=
  restoreAt (w := Stack.Window.initial) c.window d base k npc v e a ok word hp ha hn al imm nz

end M0.Runtime.Ascii
