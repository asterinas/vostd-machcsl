import M0.Runtime.Metadata.Construct.Code
import M0.Runtime.Metadata.Construct.Arithmetic
import M0.Runtime.Metadata.ReturnSegment.Spec

/-! A segment carries all frame descriptors for its physical half-open
range. Any caller may own the remaining memory, including descriptors
outside this interval that have already been filled by previous calls. -/
namespace M0.Runtime.Metadata.Construct
open MachCSL M0.Early M0.Mapped Allocation Borrow Iris
open FrameMeta (metaSP)
open Scan (Interval)
open Report (Word)

def Fresh (b : BootConfig) (x : Interval) (m : Memory) :=
  ∀ a, x.contains a → Slot.Frame b a → Slot.Cell b m a

def OccupiedAt (b : BootConfig) (x : Interval) (m : Memory) (value : PAddr) :=
  ∀ a, x.contains a → Slot.Frame b a → Fill.OwnedAt b m a value

abbrev Occupied (b : BootConfig) (x : Interval) (m : Memory) :=
  OccupiedAt b x m Fill.vtable

structure ReadyAt (dst ra : PAddr) (b : BootConfig) (x : Interval) (s : State) : Prop
    extends Unused.ReadyAt dst b x s where
  dest : dst = metaSP+224 ∨ dst = metaSP+88
  even : jumpPc ra = ra
  ret : s.regs.get 1 = ra
  fresh : Fresh b x s.mem

structure Effects (q : SegmentKind) (b : BootConfig) (x : Interval) (lo hi : Nat) (m n : Memory) : Prop
    extends Shape m n where
  keep : ∀ {a k v}, Word m a k v → apart (physical Unused.sp) 8 a k →
    (∀ i, lo ≤ i → i < hi → apart (Slot.pa b (frame x i) 5) 16 a k) → Word n a k v
  filled : ∀ i, lo ≤ i → i < hi → Fill.OwnedAt b n (frame x i) q.vtable

structure PostAt (q : SegmentKind) (dst : PAddr) (b : BootConfig) (x : Interval) (s t : State) : Prop where
  span : SpanOK b x
  trace : ∃ m u, Writes s.mem m (physical (Unused.sp+24)) 104 ∧
    Effects q b x 0 (length x) m u.mem ∧ u.regs.get 3 = s.regs.get 3 ∧
    ReturnSegment.PostAt dst s.regs u t x

abbrev Ready := ReadyAt ReturnSegment.resultAddr Scan.returnPC
abbrev Post := PostAt .early ReturnSegment.resultAddr

def contractAt [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (q : SegmentKind) (dst ra : PAddr) (b : BootConfig) (x : Interval) (s : State) : Binary.Contract GF where
  entry := q.base
  exitPC := ra
  code := rowsAt q
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜PostAt q dst b x s t⌝ ∗ t.own cpu

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (x : Interval) (s : State) : Binary.Contract GF :=
  contractAt cpu .early ReturnSegment.resultAddr Scan.returnPC b x s

end M0.Runtime.Metadata.Construct
