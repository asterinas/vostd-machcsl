import M0.Runtime.Kspace.Table.DirectMap.Next.Code
import M0.Runtime.Kspace.Table.Cursor.Inspect
import M0.Runtime.Metadata.Scan.Route

/-! Build the descriptor range from the published minimum address and
the two saved endpoints. The selector uses zero bytes if the unsigned
end is not greater than the start. This covers a wrap as well. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Next
open MachCSL M0.Early Allocation Metadata Metadata.Borrow FrameAllocator Iris
open Report (Word)

def base (start : PAddr) := ((start >>> 12) <<< 6) + Setup.metaBase
def length (r : RegMap) := r.get 18 - r.get 9
def covered (lo len : PAddr) := if lo.ult (lo + len) then len else 0
def order (bytes : PAddr) : PAddr :=
  if bytes >>> 39 ≠ 0 then 4 else if bytes >>> 30 ≠ 0 then 3 else
    if bytes >>> 21 ≠ 0 then 2 else 1

theorem order_eq (bytes : PAddr) :
    order bytes = if 2^39 ≤ bytes.toNat then 4 else if 2^30 ≤ bytes.toNat then 3 else
      if 2^21 ≤ bytes.toNat then 2 else 1 := by
  have ge (k : Nat) : (bytes >>> k ≠ 0) ↔ 2^k ≤ bytes.toNat := by
    rw [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change ¬ bytes.toNat / 2^k = 0 ↔ _
    rw [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    exact Nat.not_lt
  simp only [order,ge]

structure Ready (s : State) (d : Nat) (start : PAddr) : Prop where
  room : Cursor.Room d
  stack : s.regs.get 2 = Stack.addr d
  space : Walk.StackSpace s.mem
  first : Word s.mem trackingStartPA 8 start

structure Post (s t : State) (d : Nat) (start : PAddr) : Prop where
  stack : t.regs.get 2 = Stack.addr d
  result : t.regs.get 10 = Stack.addr d + 208
  table : t.regs.get 11 = Stack.addr d
  token : t.regs.get 12 = Stack.addr d + 327
  source : t.regs.get 13 = location
  interval : t.regs.get 14 = Stack.addr d + 32
  level : t.regs.get 15 = order (covered (base start) (length s.regs))
  ra : t.regs.get 1 = returnPC
  beginAt : t.regs.get 19 = base start
  size : t.regs.get 20 = length s.regs
  first : Word t.mem (Cursor.lo d) 8 (base start)
  last : Word t.mem (Cursor.hi d) 8 (base start + length s.regs)
  keeps : ∀ k : BitVec 5, k ∉ [1,10,11,12,13,14,15,19,20] → t.regs.get k = s.regs.get k
  space : Walk.StackSpace t.mem
  writes : Writes s.mem t.mem (Cursor.lo d) 16

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (s : State) (d : Nat) (start : PAddr) : Binary.Contract GF where
  entry := entry
  exitPC := exitPC
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post s t d start⌝ ∗ t.own cpu

end M0.Runtime.Kspace.Table.DirectMap.Next
