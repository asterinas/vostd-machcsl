import M0.Runtime.Format.Slots
import M0.Runtime.LowerHex.Code

/-! The positive, unpadded path through Formatter::pad_integral and its
write_prefix helper. The formatter has neither a sign nor an alternate
prefix, so it tail-calls the writer with the original byte slice.
Slots count downwards from the caller's current SP. -/
namespace M0.Runtime.PadIntegral
open MachCSL M0.Early M0.Mapped Iris Iris.BI
open Format.Spill

structure Layout where
  entry : PAddr
  helper : PAddr
  writer : PAddr
  callee : LowerHex.Ref

structure Stack where
  sp : PAddr
  base : PAddr
  size : Nat
  top : Nat

def Stack.mem (s : Stack) (xs : Bytes) (m : Memory) : Memory := ⟨s.base,s.size,xs⟩ :: m
def Stack.outer (s : Stack) := s.sp + (-128)
def Stack.inner (s : Stack) := s.outer + (-48)

def Slot (s : Stack) (bank : RamBank) (sp : PAddr) (k : BitVec 12) (i : Nat) : Prop :=
  let va := sp + BitVec.signExtend 64 k
  let span := Span.mk s.base s.size (fun _ => 0)
  legal va 8 bank = true ∧ span.covers (physical va) 8 = true ∧
    span.offset (physical va) = slot s.top i

def saved : List (BitVec 5) := [1,8,9,18,19,20,21,22,23,24,25,26,27]
def helperSaved : List (BitVec 5) := [1,8,9,18,19]

structure Valid (s : Stack) (bank : RamBank) : Prop where
  room : 176 ≤ s.top
  outer : ∀ j : Fin 13, Slot s bank s.outer (BitVec.ofNat 12 (120 - 8*j.val)) j.val
  inner : ∀ j : Fin 5, Slot s bank s.inner (BitVec.ofNat 12 (40 - 8*j.val)) (16+j.val)

def pushed (s : Stack) (r : RegMap) (xs : Bytes) := pushAll s.top r xs saved 0

structure Formatter where
  receiver : PAddr
  table : PAddr

def checked (s : Stack) (r : RegMap) :=
  let q := ((((r.set 2 s.outer).set 8 (r.get 15)).set 9 (r.get 14)).set 19
    (r.get 13)).set 20 (r.get 12)
  let q := (((q.set 18 (r.get 10)).set 22 0x62000020).set 10 (0x62000020#64 <<< 42)).set 10 0
  (((q.set 11 (-1)).set 21 (-1)).set 24 (r.get 15)).set 10 (0x62000020#64 <<< 40)

def helperArgs (l : Layout) (s : Stack) (f : Formatter) (r : RegMap) :=
  let q := checked s r
  let q := (((q.set 20 0).set 26 0).set 22 f.receiver).set 18 f.table
  let q := (((q.set 10 f.receiver).set 11 f.table).set 12 (-1)).set 13 0
  ((q.set 14 (r.get 13)).set 1 (l.callee.upper (l.entry+0xdc))).set 1 (l.entry+0xe4)

def scratch (l : Layout) (s : Stack) (f : Formatter) (r : RegMap) (xs : Bytes) :=
  pushAll s.top (helperArgs l s f r) (pushed s r xs) helperSaved 16

def Read (bank : RamBank) (m : Memory) (va : PAddr) (n : Nat) (v : BitVec (8*n)) :=
  legal va n bank = true ∧ Report.Word m (physical va) n v

/-- Read the fields from live memory after the prologue. The vtable
lookup occurs after the helper's own temporary stack writes. -/
structure Input (l : Layout) (s : Stack) (f : Formatter) (bank : RamBank)
    (r : RegMap) (xs : Bytes) (m : Memory) : Prop where
  sp : r.get 2 = s.sp
  positive : r.get 11 = 1
  flags : Read bank (s.mem (pushed s r xs) m) (r.get 10+16) 4 0x62000020
  width : Read bank (s.mem (pushed s r xs) m) (r.get 10+20) 2 0
  writer : Read bank (s.mem (pushed s r xs) m) (r.get 10) 8 f.receiver
  table : Read bank (s.mem (pushed s r xs) m) (r.get 10+8) 8 f.table
  dispatch : Read bank (s.mem (scratch l s f r xs) m) (f.table+24) 8 l.writer

def restoreRegs (before after : RegMap) (regs : List (BitVec 5)) :=
  regs.foldl (fun q j => q.set j (before.get j)) after

def helperResult (s : Stack) (r : RegMap) :=
  let q := (((r.set 2 s.inner).set 8 (r.get 14)).set 9 (r.get 13)).set 18 (r.get 11)
  let q := ((q.set 11 (-1)).set 19 (r.get 10)).set 10 0
  (restoreRegs r q helperSaved).set 2 s.outer

def forwarded (l : Layout) (s : Stack) (f : Formatter) (r : RegMap) :=
  let q := helperResult s (helperArgs l s f r)
  let q := (((q.set 6 l.writer).set 10 f.receiver).set 11 (r.get 14)).set 12 (r.get 15)
  (restoreRegs r q saved).set 2 s.sp

theorem outside {s : Stack} {bank : RamBank} (ok : Valid s bank)
    (l : Layout) (f : Formatter) (r : RegMap) (xs : Bytes) (j : Nat)
    (away : j < s.top - 176 ∨ s.top ≤ j) : scratch l s f r xs j = xs j := by
  have := ok.room
  unfold scratch pushed
  rw [Format.Spill.outside _ _ _ _ _ (by change 168 ≤ _; omega)
    (by change j < s.top - 168 ∨ s.top - 128 ≤ j; omega),
    Format.Spill.outside _ _ _ _ _ (by change 104 ≤ _; omega)
    (by change j < s.top - 104 ∨ s.top - 0 ≤ j; omega)]

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def contract (cpu : CPU) (l : Layout) (s : Stack) (f : Formatter) (sites : List Site)
    (r : RegMap) (xs : Bytes) (m : Memory) : Binary.Contract GF where
  entry := l.entry
  pre := (Early.State.mk r (s.mem xs m)).own cpu
  code := Early.code sites
  exitPC := l.writer
  post := (Early.State.mk (forwarded l s f r) (s.mem (scratch l s f r xs) m)).own cpu

end M0.Runtime.PadIntegral
