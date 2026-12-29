import M0.Runtime.Metadata.Inventory.Code
import M0.Runtime.Metadata.ResumeScan.Spec
import M0.Runtime.Metadata.Construct.Spec
import M0.Runtime.Metadata.Scan.Enumeration
import M0.Runtime.Metadata.Mark.Source

/-! Initialize frame metadata for the complete set difference. The
collector may produce no interval. A nonempty result initializes each
of its frames and retains the fresh cells outside the covered set. -/
namespace M0.Runtime.Metadata.Inventory
open MachCSL M0.Early Allocation Borrow Iris
open FrameMeta (metaSP)
open Scan (Model Item model)

abbrev exitPC := ResumeScan.endPC

structure Ready (b : BootConfig) (c : Pools.Cursors) (s : State) : Prop where
  inputs : Scan.Inputs (model b c) s.mem
  outcome : Scan.Outcome (model b c) s (model b c).first
  source : Mark.Source b s
  fresh : Slot.Fresh b s.mem

def Outside (m : Model) (xs : List Item) (a : PAddr) : Prop :=
  ∀ i ∈ xs, ¬(m.piece i).contains a

/-- Protect caller words outside both stack scratch ranges and below the
first allocator page. This includes the released boot-page-table lock. -/
def stable (a : PAddr) (n : Nat) : Prop :=
  apart (physical (Unused.sp+24)) 104 a n ∧ apart (physical Unused.sp) 8 a n ∧
  apart (physical ReturnSegment.resultAddr) 24 a n ∧ a.toNat + n ≤ Input.Tail.apPA.toNat ∧
  apart Scan.scratch 112 a n

instance (a : PAddr) (n : Nat) : Decidable (stable a n) := by unfold stable; infer_instance

def Preserves (s t : State) := ∀ {a n x}, Report.Word s.mem a n x → stable a n → Report.Word t.mem a n x

structure Post (b : BootConfig) (c : Pools.Cursors) (s t : State) : Prop where
  sp : t.regs.get 2 = metaSP
  gp : t.regs.get 3 = s.regs.get 3
  inputs : Scan.Inputs (model b c) t.mem
  source : Mark.Source b t
  shape : Shape s.mem t.mem
  preserved : Preserves s t
  cell : ∀ a, Slot.Frame b a → Outside (model b c) (model b c).pieces a → Slot.Cell b t.mem a
  occupied : ∀ i ∈ (model b c).pieces, Construct.Occupied b ((model b c).piece i) t.mem

theorem Post.keep {b : BootConfig} {c : Pools.Cursors} {s t : State} {a n x}
    (h : Post b c s t) (old : Report.Word s.mem a n x) (ok : stable a n := by decide +kernel) :
    Report.Word t.mem a n x := h.preserved old ok

theorem Post.space {b : BootConfig} {c : Pools.Cursors} {s t : State}
    (h : Post b c s t) : Walk.StackSpace t.mem := h.inputs.space

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (c : Pools.Cursors) (s : State) : Binary.Contract GF where
  entry := Scan.endpoint (model b c).first
  exitPC := exitPC (model b c)
  code := rows
  pre := s.own cpu
  post := iprop% ∃ t : State, ⌜Post b c s t⌝ ∗ t.own cpu

end M0.Runtime.Metadata.Inventory
