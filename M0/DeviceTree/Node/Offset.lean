import M0.DeviceTree.Node.Size

/-! Decode the offset of a property name and prove that the masked
payload size is precisely FDT's four-byte alignment calculation. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay M0.Rust.Fdt
set_option maxHeartbeats 7000000
set_option maxRecDepth 65536

def paddedSize (x : Four) : PAddr := BitVec.ofNat 64 (Fdt.align4 x.value.toNat)

private theorem clearLow (v : PAddr) :
    v &&& (0xfffffffffffffffc : PAddr) = (v >>> 2) <<< 2 := by
  rw [show (0xfffffffffffffffc : PAddr) = BitVec.allOnes 64 <<< 2 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes]
  by_cases h : i < 2
  · simp [h]
  simp [h, hi, show i-2 < 64 by omega, show 2 + (i-2) = i by omega]

theorem align (x : Four) :
    (BitVec.setWidth 64 x.value + 3) &&& 0x1fffffffc = paddedSize x := by
  let v := BitVec.setWidth 64 x.value + 3
  have size : v.toNat = x.value.toNat + 3 := by
    simp [v]
    omega
  have bound : v &&& 0x1ffffffff = v := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change v.toNat &&& (2^33 - 1) = v.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  change v &&& 0x1fffffffc = _
  rw [show (0x1fffffffc : PAddr) = 0x1ffffffff &&& 0xfffffffffffffffc by decide,
    ← BitVec.and_assoc, bound, clearLow]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, size, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, paddedSize, BitVec.toNat_ofNat]
  rfl

theorem paddedSize_eq (x : Four) : (paddedSize x).toNat = Fdt.align4 x.value.toNat := by
  rw [paddedSize, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold Fdt.align4
  omega

def nameWord (r : RegMap) (v len : PAddr) (x y : Four) :=
  let r := ((lengthRead r v len x).set 15 (u y.b)).set 16 (u y.c)
  let r := (r.set 17 (u y.a)).set 5 (sx y.d)
  let r := ((r.set 15 (u y.b <<< 8)).set 6 (u y.c <<< 16)).set 17 y.low
  let r := ((r.set 15 (sx y.d <<< 24)).set 6 y.high).set 15 1
  ((r.set 17 y.raw).set 6 0x200000000).set 5 (sx y.d &&& 0xff)

def nameParts (r : RegMap) (v len : PAddr) (x y : Four) :=
  let r := (nameWord r v len x y).set 16 (u y.c <<< 8)
  let r := (r.set 16 ((u y.c <<< 8) ||| (sx y.d &&& 0xff))).set 13 (y.raw &&& 0xff00)
  let r := (r.set 17 (y.raw <<< 24)).set 5 ((y.raw &&& 0xff00) <<< 8)
  let r := (r.set 13 (BitVec.setWidth 64 x.value + 3)).set 6 0x1fffffffc
  r.set 16 y.partialWord

def nameRead (r : RegMap) (v len : PAddr) (x y : Four) :=
  let r := (nameParts r v len x y).set 13 (paddedSize x)
  (r.set 18 (v+12)).set 10 y.assembled

section
variable [win : Runtime.Stack.Window]

theorem readName (c : Runtime.Stack.Context) (r : RegMap) {st : Bytes} {m : Memory} {v len : PAddr}
    (x : Four) {y : Four} (atY : Located c.bank st m v 8 y)
    (bound : 12 + Fdt.align4 x.value.toNat ≤ len.toNat) :
    program.run c.bank (rv_pc% KA.nodeProperty [49]) (Runtime.Stack.frame (lengthRead r v len x) st m) 1 =
      some ((rv_pc% KA.nodeProperty [74]), Runtime.Stack.frame (nameRead r v len x y) st m) := by
  have cond : bcond .BLTU ((nameRead r v len x y).get 14) ((nameRead r v len x y).get 13) = false := by
    change bcond .BLTU (len-12) (paddedSize x) = false
    simp only [bcond, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub, paddedSize_eq]
    change ¬ (2^64 - 12 + len.toNat)%(2^64) < Fdt.align4 x.value.toNat
    omega
  rw [one Blocks.nodeProperty_at49]
  simp only [sites, Blocks.nodeProperty_at49, basic, Option.getD_some]
  rw [Runtime.Stack.byteLoad false 15 10 9 (rv_pc% KA.nodeProperty [50]) atY.b,
      Runtime.Stack.byteLoad false 16 10 10 (rv_pc% KA.nodeProperty [51]) atY.c,
      Runtime.Stack.byteLoad false 17 10 8 (rv_pc% KA.nodeProperty [52]) atY.a,
      Runtime.Stack.byteLoad true 5 10 11 (rv_pc% KA.nodeProperty [53]) atY.d]
  rw [Runtime.Stack.core (rv_pc% KA.nodeProperty [54]) 15 (withWord (u y.b) (· <<< 8)), withWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [55]) 6 (withWord (u y.c) (· <<< 16)), withWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [56]) 17 (applyWord (· ||| ·) (u y.b <<< 8) (u y.a)), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [57]) 15 (withWord (sx y.d) (· <<< 24)), withWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [58]) 6 (applyWord (· ||| ·) (sx y.d <<< 24) (u y.c <<< 16)), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [59]) 15 1,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [60]) 17 (applyWord (· ||| ·) y.high y.low), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [61]) 6 0x200000000,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [62]) 5 (applyWord (· &&& ·) (sx y.d) 0xff), applyWord_eq]
  change Early.run _ (Runtime.Stack.frame (nameWord r v len x y) _ m) _ _ = _
  rw [Runtime.Stack.core (rv_pc% KA.nodeProperty [63]) 16 (withWord (u y.c) (· <<< 8)), withWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [64]) 16
        (applyWord (· ||| ·) (u y.c <<< 8) (sx y.d &&& 0xff)), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [65]) 13 (applyWord (· &&& ·) y.raw 0xff00), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [66]) 17 (withWord y.raw (· <<< 24)), withWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [67]) 5 (withWord (y.raw &&& 0xff00) (· <<< 8)), withWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [68]) 13 (applyWord (· + ·) (BitVec.setWidth 64 x.value) 3), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [69]) 6 0x1fffffffc,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [70]) 16 (applyWord (· ||| ·) (y.raw <<< 24)
        ((u y.c <<< 8) ||| (sx y.d &&& 0xff))), applyWord_eq]
  change Early.run _ (Runtime.Stack.frame (nameParts r v len x y) _ m) _ _ = _
  rw [Runtime.Stack.core (rv_pc% KA.nodeProperty [71]) 13 (applyWord (· &&& ·)
        (BitVec.setWidth 64 x.value + 3) 0x1fffffffc), applyWord_eq, align,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [72]) 18 (applyWord (· + ·) v 12), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [73]) 10 (applyWord (· ||| ·) y.partialWord
        ((y.raw &&& 0xff00) <<< 8)), applyWord_eq]
  change Early.run _ (Runtime.Stack.frame (nameRead r v len x y) _ m) _ _ = _
  rw [Runtime.Stack.branch .BLTU 14 13 8 false (rv_pc% KA.nodeProperty [74]) cond]
  rfl
end

end M0.Runtime.Node.Property
