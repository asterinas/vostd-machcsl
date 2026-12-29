import M0.DeviceTree.Node.Word

/-! Decode the big-endian property length and perform the unsigned
check against the number of bytes after the three-word header. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Rust.Fdt
set_option maxHeartbeats 7000000
set_option maxRecDepth 65536

section
variable [win : Runtime.Stack.Window]

structure Located (bank : RamBank) (st : Bytes) (m : Memory) (v : PAddr) (off : Nat)
    (x : Four) : Prop where
  a : Runtime.Stack.ByteAt bank st m (v + BitVec.ofNat 64 (off + 0)) x.a
  b : Runtime.Stack.ByteAt bank st m (v + BitVec.ofNat 64 (off + 1)) x.b
  c : Runtime.Stack.ByteAt bank st m (v + BitVec.ofNat 64 (off + 2)) x.c
  d : Runtime.Stack.ByteAt bank st m (v + BitVec.ofNat 64 (off + 3)) x.d

def beginSize (r : RegMap) (v len : PAddr) (x : Four) :=
  let r := ((fullRegs r v len).set 13 (u x.b)).set 15 (u x.c)
  let r := ((r.set 16 (u x.a)).set 17 (sx x.d)).set 5 0x10000
  let r := (r.set 13 (u x.b <<< 8)).set 6 (u x.c <<< 16)
  let r := ((r.set 16 x.low).set 13 (sx x.d <<< 24)).set 6 x.high
  ((r.set 13 0xff00).set 17 (sx x.d &&& 0xff)).set 16 x.raw

def valueSize (r : RegMap) (v len : PAddr) (x : Four) :=
  let r := ((beginSize r v len x).set 15 (u x.c <<< 8)).set 5 (x.raw <<< 24)
  let r := (r.set 16 (x.raw &&& 0xff00)).set 15 ((u x.c <<< 8) ||| (sx x.d &&& 0xff))
  let r := (r.set 16 ((x.raw &&& 0xff00) <<< 8)).set 15 x.partialWord
  (r.set 15 x.assembled).set 15 (x.assembled <<< 32)

def lengthRead (r : RegMap) (v len : PAddr) (x : Four) :=
  ((valueSize r v len x).set 14 (len-12)).set 9 (BitVec.setWidth 64 x.value)

theorem readSize (c : Runtime.Stack.Context) (r : RegMap) {st : Bytes} {m : Memory} {v len : PAddr}
    {x : Four} (atX : Located c.bank st m v 4 x) (bound : 12 + x.value.toNat ≤ len.toNat) :
    program.run c.bank header (Runtime.Stack.frame (fullRegs r v len) st m) 1 =
      some ((rv_pc% KA.nodeProperty [49]), Runtime.Stack.frame (lengthRead r v len x) st m) := by
  have cond : bcond .BLTU ((lengthRead r v len x).get 14) ((lengthRead r v len x).get 9) = false := by
    change bcond .BLTU (len-12) (BitVec.setWidth 64 x.value) = false
    simp only [bcond, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub, BitVec.toNat_setWidth]
    change ¬ (2^64 - 12 + len.toNat)%(2^64) < x.value.toNat % (2^64)
    omega
  rw [one Blocks.nodeProperty_at25]
  simp only [sites, Blocks.nodeProperty_at25, basic, Option.getD_some]
  rw [Runtime.Stack.byteLoad false 13 10 5 (rv_pc% KA.nodeProperty [26]) atX.b,
      Runtime.Stack.byteLoad false 15 10 6 (rv_pc% KA.nodeProperty [27]) atX.c,
      Runtime.Stack.byteLoad false 16 10 4 (rv_pc% KA.nodeProperty [28]) atX.a,
      Runtime.Stack.byteLoad true 17 10 7 (rv_pc% KA.nodeProperty [29]) atX.d]
  rw [Runtime.Stack.core (rv_pc% KA.nodeProperty [30]) 5 0x10000,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [31]) 13 (withWord (u x.b) (· <<< 8)), withWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [32]) 6 (withWord (u x.c) (· <<< 16)), withWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [33]) 16 (applyWord (· ||| ·) (u x.b <<< 8) (u x.a)), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [34]) 13 (withWord (sx x.d) (· <<< 24)), withWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [35]) 6 (applyWord (· ||| ·) (sx x.d <<< 24) (u x.c <<< 16)), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [36]) 13 0xff00,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [37]) 17 (applyWord (· &&& ·) (sx x.d) 0xff), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [38]) 16 (applyWord (· ||| ·) x.high x.low), applyWord_eq]
  change Early.run _ (Runtime.Stack.frame (beginSize r v len x) _ m) _ _ = _
  rw [Runtime.Stack.core (rv_pc% KA.nodeProperty [39]) 15 (withWord (u x.c) (· <<< 8)), withWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [40]) 5 (withWord x.raw (· <<< 24)), withWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [41]) 16 (applyWord (· &&& ·) x.raw 0xff00), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [42]) 15
        (applyWord (· ||| ·) (u x.c <<< 8) (sx x.d &&& 0xff)), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [43]) 16 (withWord (x.raw &&& 0xff00) (· <<< 8)), withWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [44]) 15 (applyWord (· ||| ·) (x.raw <<< 24)
        ((u x.c <<< 8) ||| (sx x.d &&& 0xff))), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [45]) 15 (applyWord (· ||| ·) x.partialWord
        ((x.raw &&& 0xff00) <<< 8)), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [46]) 15 (withWord x.assembled (· <<< 32)), withWord_eq]
  change Early.run _ (Runtime.Stack.frame (valueSize r v len x) _ m) _ _ = _
  rw [Runtime.Stack.core (rv_pc% KA.nodeProperty [47]) 14 (applyWord (· + ·) len (-12)),
      show applyWord (· + ·) len (-12) = len-12 by rw [applyWord_eq, BitVec.sub_eq_add_neg],
      Runtime.Stack.core (rv_pc% KA.nodeProperty [48]) 9 (withWord (x.assembled <<< 32) (· >>> 32)),
      withWord_eq, Four.decoded]
  change Early.run _ (Runtime.Stack.frame (lengthRead r v len x) _ m) _ _ = _
  rw [Runtime.Stack.branch .BLTU 14 9 0x98 false (rv_pc% KA.nodeProperty [49]) cond]
  rfl
end

end M0.Runtime.Node.Property
