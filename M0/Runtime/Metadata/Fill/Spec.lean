import M0.Runtime.Metadata.Fill.Code
import M0.Runtime.Metadata.Unused.Spec
import M0.Runtime.Metadata.Borrow.Slot.Proof

/-! One complete frame claim. The first copy materializes the vtable
address and the release value. The repeated copy receives them in a7
and a6 and may use any remaining tracked frame. -/
namespace M0.Runtime.Metadata.Fill
open MachCSL M0.Early Allocation Borrow Iris
open Claim (Kind)
open Report (Word)

def vtable := SegmentKind.early.vtable
def increment : PAddr := 1 <<< 51

structure ReadyAt (q : SegmentKind) (k : Kind) (b : BootConfig) (s : State) (a : PAddr) : Prop where
  frame : Slot.Frame b a
  cell : Slot.Cell b s.mem a
  addr : s.regs.get (Claim.src k) = Slot.va a 5
  sentinel : s.regs.get (Claim.expected k) = -1
  descriptor : s.regs.get (baseReg k) = Unused.cursor a
  table : k = .next → s.regs.get 17 = q.vtable
  count : k = .next → s.regs.get 16 = 1

def claimed (k : Kind) (r : RegMap) :=
  (r.set (Claim.old k) (-1)).set (Claim.result k) 0

def prepared (q : SegmentKind) (r : RegMap) : Kind → RegMap
  | .first => ((r.set 16 1).set 17 q.vtable).set 29 increment
  | .next => r

def resultAt (q : SegmentKind) (k : Kind) (r : RegMap) := prepared q (claimed k r) k
def result := resultAt .early

structure OwnedAt (b : BootConfig) (m : Memory) (a value : PAddr) : Prop where
  table : Word m (Slot.pa b a 6) 8 value
  count : Word m (Slot.pa b a 5) 8 1
  side : Slot.Side b m a

theorem OwnedAt.keep {b : BootConfig} {m t : Memory} {a v x : PAddr} {n : Nat}
    (old : OwnedAt b m a v) (writes : Writes m t x n)
    (sep : ∀ j, j < 8 → apart x n (Slot.pa b a j) 8) : OwnedAt b t a v :=
  ⟨writes.keep old.table (sep 6 (by decide)),writes.keep old.count (sep 5 (by decide)),
    old.side.keep writes sep⟩

abbrev Owned (b : BootConfig) (m : Memory) (a : PAddr) := OwnedAt b m a vtable

structure PostAt (q : SegmentKind) (k : Kind) (b : BootConfig) (s t : State) (a : PAddr) : Prop where
  regs : t.regs = resultAt q k s.regs
  writes : Writes s.mem t.mem (Slot.pa b a 5) 16
  owned : OwnedAt b t.mem a q.vtable
  table : t.regs.get 17 = q.vtable
  one : t.regs.get 16 = 1

abbrev Ready := ReadyAt .early
abbrev Post := PostAt .early

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (q : SegmentKind) (k : Kind) (b : BootConfig) (s : State) (a : PAddr) : Binary.Contract GF where
  entry := Claim.entryAt q k
  exitPC := exitPCAt q k
  code := rowsAt q k
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜PostAt q k b s t a⌝ ∗ t.own cpu

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (k : Kind) (b : BootConfig) (s : State) (a : PAddr) : Binary.Contract GF :=
  contractAt cpu .early k b s a

end M0.Runtime.Metadata.Fill
