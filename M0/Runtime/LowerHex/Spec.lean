import M0.Code.Block
import M0.Runtime.Allocation.Memory

/-! Contract for the digit-producing part of RV64 LowerHex::fmt, from
the loaded input through the call to Formatter::pad_integral. The caller
owns the enclosing span. Offsets within that span may vary independently
of code and data placement. -/
namespace M0.Runtime.LowerHex
open MachCSL M0.Early M0.Mapped Iris Iris.BI

abbrev Byte := BitVec 8
def ascii (n : Nat) : Byte := BitVec.ofNat 8 (if n < 10 then 48 + n else 87 + n)

/-- Least significant digit first, in the order in which stores retire.
The last digit is the only digit allowed to end the recursion. -/
inductive Encoding : Nat → List Byte → Prop
  | last {x} (small : x < 16) : Encoding x [ascii x]
  | more {x ds} (large : 16 ≤ x) (rest : Encoding (x / 16) ds) :
      Encoding x (ascii (x % 16) :: ds)

def deposit (st : Bytes) (top : Nat) : List Byte → Bytes
  | [] => st
  | d :: tail => deposit (write st (top-1) 1 d) (top-1) tail

theorem outside {top j : Nat} (st : Bytes) (ds : List Byte)
    (fits : ds.length ≤ top) (h : j < top - ds.length ∨ top ≤ j) :
    deposit st top ds j = st j := by
  induction ds generalizing top st with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.length_cons] at fits h
    rw [deposit,ih _ (by omega) (by omega),write,ite_eq_right (by omega)]

theorem digit {top i : Nat} (st : Bytes) (ds : List Byte)
    (fits : ds.length ≤ top) (hi : i < ds.length) :
    deposit st top ds (top - 1 - i) = ds[i]'hi := by
  induction ds generalizing top st i with
  | nil => simp at hi
  | cons d ds ih =>
    simp only [List.length_cons] at fits hi
    rw [deposit]
    cases i with
    | zero =>
      rw [outside _ _ (by omega) (by omega),write,Nat.sub_zero,ite_eq_left (by omega),Nat.sub_self]
      change BitVec.extractLsb' 0 8 d = d
      simp
    | succ i =>
      rw [show top-1-(i+1) = top - 1 - 1 - i by omega,ih _ (by omega) (by omega)]
      rfl

structure Layout where
  entry : PAddr
  table : PAddr
  prefixAddr : PAddr
  pad : PAddr

structure Buffer where
  sp : PAddr
  base : PAddr
  size : Nat
  top : Nat

def Buffer.mem (b : Buffer) (xs : Bytes) (m : Memory) : Memory := ⟨b.base,b.size,xs⟩ :: m
def Buffer.cursor (b : Buffer) (k : Nat) := b.sp + 23 - BitVec.ofNat 64 k

/-- Reading the completed slice needs only the stack geometry. -/
structure BufferValid (b : Buffer) (bank : RamBank) : Prop where
  room : 16 ≤ b.top
  fits : b.top ≤ b.size
  stack : ∀ k : Fin 16, legal (b.cursor k) 1 bank = true ∧
    (physical (b.cursor k)).toNat = b.base.toNat + (b.top - 1 - k.val)

structure Valid (l : Layout) (b : Buffer) (bank : RamBank) (m : Memory) : Prop
    extends BufferValid b bank where
  lut : ∀ i : Fin 16, let a := l.table + BitVec.ofNat 64 i.val
    legal a 1 bank = true ∧ ∀ xs, Report.Word (b.mem xs m) (physical a) 1 (ascii i.val)

structure Input (b : Buffer) (r : RegMap) (x : PAddr) : Prop where
  stack : r.get 2 = b.sp
  value : r.get 10 = x
  count : r.get 15 = 0

/-- The slice points to the suffix of the 16-byte buffer in normal
display order. The old return address is above the write footprint. -/
structure Output (l : Layout) (b : Buffer) (r : RegMap) (x : PAddr)
    (q : RegMap) (ds : List Byte) : Prop where
  digits : Encoding x.toNat ds
  nonempty : 0 < ds.length
  bounds : ds.length ≤ 16
  ra : q.get 1 = l.entry + 64
  formatter : q.get 10 = r.get 16
  positive : q.get 11 = 1
  prefixPtr : q.get 12 = l.prefixAddr
  prefixLen : q.get 13 = 2
  dataPtr : q.get 14 = b.sp + 24 - BitVec.ofNat 64 ds.length
  dataLen : q.get 15 = BitVec.ofNat 64 ds.length
  keep : ∀ j, j ≠ 1 → (j < 10 ∨ 15 < j) → q.get j = r.get j

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (l : Layout) (b : Buffer) (sites : List Site)
    (r : RegMap) (x : PAddr) (st : Bytes) (m : Memory) : Binary.Contract GF where
  entry := l.entry
  pre := (Early.State.mk r (b.mem st m)).own cpu
  code := Early.code sites
  exitPC := l.pad
  post := iprop% ∃ q ds, ⌜Output l b r x q ds⌝ ∗
    (Early.State.mk q (b.mem (deposit st b.top ds) m)).own cpu

end M0.Runtime.LowerHex
