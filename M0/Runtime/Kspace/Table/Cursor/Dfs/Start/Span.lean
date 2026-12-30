import M0.Runtime.Kspace.Table.Cursor.Dfs.Start.Code

/-! Compute the half-open range of PTE indices for an arbitrary
nonempty request within a level-two, three or four subtree. Addresses
are measured relative to the subtree base, including the high half. -/
namespace M0.Runtime.Kspace.Table.Cursor.Dfs.Start
open MachCSL LeanRV64D M0.Early

set_option maxRecDepth 65536
set_option maxHeartbeats 1300000

inductive Depth where
  | second
  | third
  | fourth

namespace Depth

def level : Depth → BitVec 8
  | .second => 2
  | .third => 3
  | .fourth => 4

def bits : Depth → Nat
  | .second => 21
  | .third => 30
  | .fourth => 39

def width (l : Depth) := 2 ^ l.bits
def word (l : Depth) : PAddr := BitVec.ofNat 64 l.width
def tag (l : Depth) : PAddr := l.level.setWidth 64
def factor (l : Depth) := (l.tag <<< 3) + l.tag
def arg (l : Depth) := l.factor + 55
def count (l : Depth) := l.arg &&& 63

theorem allowed (l : Depth) : bcond .BEQ l.tag 1 = false ∧ bcond .BGEU l.count 52 = false := by
  cases l <;> decide +kernel

theorem stride (l : Depth) :
    (4096 : PAddr) <<< Sail.BitVec.extractLsb l.arg 5 0 = l.word := by
  cases l <;> decide +kernel

theorem mask (l : Depth) (x : PAddr) :
    ((l.word + (-1)) &&& x).toNat = x.toNat % l.width := by
  rw [BitVec.toNat_and,Nat.and_comm,show (l.word + (-1)).toNat = 2^l.bits - 1 by
    cases l <;> decide +kernel]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem shifted (l : Depth) (x : PAddr) :
    x >>> Sail.BitVec.extractLsb (l.count + 12) 5 0 = BitVec.ofNat 64 (x.toNat / l.width) := by
  apply BitVec.eq_of_toNat_eq
  change (x >>> (Sail.BitVec.extractLsb (l.count + 12) 5 0).toNat).toNat = _
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.isLt)]
  rw [show (Sail.BitVec.extractLsb (l.count + 12) 5 0).toNat = l.bits by cases l <;> decide +kernel]
  rfl

end Depth

structure Slice where
  depth : Depth
  base : PAddr
  low : PAddr
  high : PAddr

namespace Slice

def beginOffset (r : Slice) := r.low - r.base
def endOffset (r : Slice) := r.high - r.base
def first (r : Slice) := r.beginOffset.toNat / r.depth.width
def full (r : Slice) := r.endOffset.toNat / r.depth.width
def extra (r : Slice) := if r.endOffset.toNat % r.depth.width = 0 then 0 else 1
def stop (r : Slice) := r.full + r.extra

structure Valid (r : Slice) : Prop where
  ordered : r.beginOffset.toNat < r.endOffset.toNat
  inside : r.endOffset.toNat ≤ 512 * r.depth.width

theorem indices {r : Slice} (h : Valid r) : r.first < r.stop ∧ r.stop ≤ 512 := by
  obtain ⟨lt,upper⟩ := h
  unfold stop first full extra
  by_cases zero : r.endOffset.toNat % r.depth.width = 0 <;>
    simp only [zero,ite_true,ite_false] <;> cases dep : r.depth <;>
    rw [dep] at upper zero <;> simp only [Depth.width,Depth.bits] at * <;> omega

theorem tailBit (r : Slice) :
    (if (0 : PAddr).ult ((r.depth.word + (-1)) &&& r.endOffset) then 1 else 0 : PAddr) =
      BitVec.ofNat 64 r.extra := by
  simp only [BitVec.ult_iff_toNat_lt,Depth.mask,show (0 : PAddr).toNat = 0 by rfl,extra]
  split <;> split <;> first | rfl | omega

theorem proceed {r : Slice} (h : Valid r) :
    bcond .BGEU (BitVec.ofNat 64 r.first) (BitVec.ofNat 64 r.stop) = false := by
  have := indices h
  simp only [bcond,Bool.not_eq_false',BitVec.ult_iff_toNat_lt,BitVec.toNat_ofNat]
  omega

end Slice
end M0.Runtime.Kspace.Table.Cursor.Dfs.Start
