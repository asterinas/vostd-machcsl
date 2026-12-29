import M0.DeviceTree.Node.Offset

/-! The property decoder advances the actual slice stored in the
caller's frame and calls str_at_offset with the decoded name offset. -/

namespace M0.Runtime.Node.Property
open MachCSL LeanRV64D M0.Bare M0.Early M0.Mapped M0.Runtime.Replay
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def following (v : PAddr) (x : Four) := v + 12 + paddedSize x
def remaining (len : PAddr) (x : Four) := len - 12 - paddedSize x

def pending (r : RegMap) (v len : PAddr) (x y : Four) :=
  (nameRead r v len x y).set 15 (following v x)

def writeRegs (r : RegMap) (v len : PAddr) (x y : Four) :=
  let r := ((pending r v len x y).set 13 (remaining len x)).set 14 0
  let r := (r.set 14 (-1)).set 13 (remaining len x)
  r.set 10 (y.assembled <<< 32)

def updatedStack (st : Bytes) (v len : PAddr) (x : Four) (dst : Nat) :=
  write (write st dst 8 (following v x)) (dst+8) 8 (remaining len x)

def strRegs (r : RegMap) (v len : PAddr) (x y : Four) :=
  let r := (writeRegs r v len x y).set 11 (BitVec.setWidth 64 y.value)
  let r := r.set 10 (r.get 12)
  (r.set 1 (rv_pc% KA.nodeProperty [84])).set 1 (rv_pc% KA.nodeProperty [86])

theorem noWrap (len : PAddr) (x : Four) (bound : 12 + Fdt.align4 x.value.toNat ≤ len.toNat) :
    (if (len-12).ult (remaining len x) then (1 : PAddr) else 0) = 0 := by
  have le : (remaining len x).toNat ≤ (len-12).toNat := by
    simp only [remaining, BitVec.toNat_sub, paddedSize_eq]
    change (2^64 - Fdt.align4 x.value.toNat + (2^64 - 12 + len.toNat)%(2^64))%(2^64) ≤
      (2^64 - 12 + len.toNat)%(2^64)
    omega
  simp only [BitVec.ult, decide_eq_true_eq, ite_eq_right (Nat.not_lt.mpr le)]

section
variable [win : Runtime.Stack.Window]

theorem prepareName (c : Runtime.Stack.Context) (r : RegMap) (st : Bytes) (m : Memory)
    {base out dst : Nat} (layout : Layout base out dst)
    (slice : r.get 11 = Runtime.Stack.addr dst)
    (v len : PAddr) (x y : Four) (bound : 12 + Fdt.align4 x.value.toNat ≤ len.toNat) :
    program.run c.bank (rv_pc% KA.nodeProperty [74]) (Runtime.Stack.frame (nameRead r v len x y) st m) 1 =
      some (KA.strAtOffset, Runtime.Stack.frame (strRegs r v len x y) (updatedStack st v len x dst) m) := by
  have := layout.dstFits
  have mask : applyWord (· &&& ·) (remaining len x) (-1) = remaining len x := by
    rw [applyWord_eq]
    exact BitVec.and_allOnes (x := remaining len x)
  rw [one Blocks.nodeProperty_at74]
  simp only [sites, Blocks.nodeProperty_at74, basic, Option.getD_some]
  rw [Runtime.Stack.core (rv_pc% KA.nodeProperty [75]) 15 (applyWord (· + ·) (v+12) (paddedSize x)), applyWord_eq]
  change Early.run _ (Runtime.Stack.frame (pending r v len x y) _ m) _ _ = _
  rw [Runtime.Stack.core (rv_pc% KA.nodeProperty [76]) 13 (applyWord (· - ·) (len-12) (paddedSize x)), applyWord_eq,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [77]) 14 (if (len-12).ult (remaining len x) then 1 else 0),
      noWrap len x bound, Runtime.Stack.core (rv_pc% KA.nodeProperty [78]) 14 (-1),
      Runtime.Stack.core (rv_pc% KA.nodeProperty [79]) 13 (applyWord (· &&& ·) (remaining len x) (-1)), mask,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [80]) 10 (withWord y.assembled (· <<< 32)), withWord_eq]
  change Early.run _ (Runtime.Stack.frame (writeRegs r v len x y) _ m) _ _ = _
  rw [Ascii.saveAt c 11 15 dst 0 (rv_pc% KA.nodeProperty [81]) (by exact slice) layout.dest (by omega),
      Ascii.saveAt c 11 13 dst 8 (rv_pc% KA.nodeProperty [82]) (by exact slice) layout.dest (by omega),
      Runtime.Stack.core (rv_pc% KA.nodeProperty [83]) 11 (withWord (y.assembled <<< 32) (· >>> 32)),
      withWord_eq, Four.decoded,
      Runtime.Stack.core (rv_pc% KA.nodeProperty [84]) 10 (applyWord (· + ·) 0 (r.get 12)),
      show applyWord (· + ·) 0 (r.get 12) = r.get 12 by simp [applyWord_eq]]
  rfl
end

theorem updated (st : Bytes) (v len : PAddr) (x : Four) (dst : Nat) :
    read (updatedStack st v len x dst) dst 8 = following v x ∧
    read (updatedStack st v len x dst) (dst+8) 8 = remaining len x := by
  simp (disch := omega) only [updatedStack, read_write, read_away, and_self]

end M0.Runtime.Node.Property
