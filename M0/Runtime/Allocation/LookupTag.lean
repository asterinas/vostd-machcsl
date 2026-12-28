import M0.Runtime.Allocation.LookupEntry

/-! Decode a property tag at an arbitrary structure-block cursor.
Only the first four bytes and the live slice length are read here. -/

namespace M0.Runtime.Allocation.Processors.Lookup
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
open M0.Runtime.Stack
open M0.Runtime.Node (one sites)
open M0.Runtime.Node.Property

set_option maxHeartbeats 3400000
set_option maxRecDepth 32768

def readPC := KA.cpuProperty+0x58
def checkPC := KA.cpuProperty+0x90
def callPC := KA.cpuProperty+0x94
def afterPC := KA.cpuProperty+0xa2

def head (r : RegMap) (p : PAddr) :=
  ((r.set 11 p).set 10 (r.get 10 + 4)).set 11 (p + 4)

def bytes (r : RegMap) :=
  (((r.set 12 0).set 13 0).set 14 3).set 15 0

def tagged (r : RegMap) (p : PAddr) :=
  let u := bytes (head r p)
  let s := ((u.set 12 0).set 13 0).set 14 0x03000000
  ((s.set 12 0).set 13 0x03000000).set 12 0x03000000

variable {r : RegMap} {st : Bytes} {m : Memory} {off out j : Nat} {pa q n ret : PAddr} {dt : File}

variable {u : RegMap} {p : PAddr}

theorem enough (h : Regs r u off) (bank : RamBank) (st : Bytes) (m : Memory)
    (size : 4 ≤ (u.get 10).toNat) :
    program.run bank loopPC (frame u st m) 1 = some (readPC,frame u st m) := by
  have cond : bcond .BLTU (u.get 10) (u.get 21) = false := by
    rw [h.four]
    simp only [bcond,BitVec.ult,decide_eq_false_iff_not]
    exact Nat.not_lt.mpr size
  rw [one Blocks.b607]
  simp only [sites,Blocks.b607,basic,Option.getD_some]
  rw [Runtime.Stack.branch .BLTU 10 21 0x78 false readPC cond]
  rfl

private theorem shift (p : PAddr) (k : Nat) (n : Nat) (h : k+n = 4) :
    p+4 + (-BitVec.ofNat 64 k) = p + BitVec.ofNat 64 n := by
  rw [BitVec.add_assoc,← BitVec.sub_eq_add_neg]
  have eq : 4#64 - BitVec.ofNat 64 k = BitVec.ofNat 64 n := by
    rw [show 4#64 = BitVec.ofNat 64 (n+k) by rw [Nat.add_comm,h],
      BitVec.ofNat_add,BitVec.add_sub_cancel]
  exact congrArg (p + ·) eq

theorem tag (c : Runtime.Stack.Context) (layout : Layout off out) (h : Regs r u off)
    (ptr : read st off 8 = p) (data : Node.Tag c.bank st m p 3) :
    program.run c.bank readPC (frame u st m) 1 = some (checkPC,frame (tagged u p) st m) := by
  have hi : 0x3d20 ≤ Runtime.Stack.size := by decide +kernel
  have before := layout.before
  let a := head u p
  let b := a.set 12 0
  let d := b.set 13 0
  let f := d.set 14 3
  have e₁ : effective a 11 0xffd = p+1 := shift p 3 1 rfl
  have e₂ : effective b 11 0xffe = p+2 := shift p 2 2 rfl
  have e₃ : effective d 11 0xfff = p+3 := shift p 1 3 rfl
  have e₀ : effective f 11 0xffc = p+0 := shift p 4 0 rfl
  have cond : bcond .BNE ((tagged u p).get 12) ((tagged u p).get 22) = true := by
    change bcond .BNE 0x03000000 (u.get 22) = true
    rw [h.nop]
    decide +kernel
  rw [one Blocks.b608]
  simp only [sites,Blocks.b608,basic,Option.getD_some]
  rw [Ascii.restoreAt c 11 off 0 (readPC+2) p h.sp layout.aligned (by omega) ptr,
    Runtime.Stack.core (readPC+4) 10 (applyWord (· + ·) (u.get 10) 4),
    Runtime.Stack.core (readPC+6) 11 (applyWord (· + ·) p 4),applyWord_eq,applyWord_eq]
  change Early.run _ (frame a st m) _ _ = _
  rw [Runtime.Stack.byteLoad false 12 11 0xffd (readPC+10) data.b1 e₁]
  change Early.run _ (frame b st m) _ _ = _
  rw [Runtime.Stack.byteLoad false 13 11 0xffe (readPC+14) data.b2 e₂]
  change Early.run _ (frame d st m) _ _ = _
  rw [Runtime.Stack.byteLoad true 14 11 0xfff (readPC+18) data.lo e₃]
  change Early.run _ (frame f st m) _ _ = _
  rw [Runtime.Stack.byteLoad false 15 11 0xffc (readPC+22) data.hi e₀]
  change Early.run _ (frame (bytes a) st m) _ _ = _
  rw [Runtime.Stack.core (readPC+24) 12 0, Runtime.Stack.core (readPC+26) 13 0,
    Runtime.Stack.core (readPC+28) 14 0x03000000, Runtime.Stack.core (readPC+30) 12 0,
    Runtime.Stack.core (readPC+32) 13 0x03000000, Runtime.Stack.core (readPC+34) 12 0x03000000]
  change Early.run _ (frame (tagged u p) st m) _ _ = _
  rw [Runtime.Stack.branch .BNE 12 22 0x16 true checkPC cond]
  rfl

theorem property (h : Regs r u off) (p : PAddr) (bank : RamBank) (st : Bytes) (m : Memory) :
    program.run bank checkPC (frame (tagged u p) st m) 1 =
      some (callPC,frame (tagged u p) st m) := by
  have cond : bcond .BNE ((tagged u p).get 12) ((tagged u p).get 24) = false := by
    change bcond .BNE 0x03000000 (u.get 24) = false
    rw [h.prop]
    decide +kernel
  rw [one Blocks.b609]
  simp only [sites,Blocks.b609,basic,Option.getD_some]
  rw [Runtime.Stack.branch .BNE 12 24 0x3c false callPC cond]
  rfl

end M0.Runtime.Allocation.Processors.Lookup
