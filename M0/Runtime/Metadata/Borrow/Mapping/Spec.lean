import M0.Runtime.Metadata.Borrow.Mapping.Code
import M0.Runtime.Metadata.Borrow.Grow.Spec
import M0.Runtime.Metadata.Borrow.Captured.Budget
import M0.Runtime.Metadata.Borrow.Leaf.Spec

/-! A cursor budget determines which machine PC is reached. The
physical page tree and remaining RAM are kept on all branches,
including a partial descent that cannot allocate another child. -/
namespace M0.Runtime.Metadata.Borrow.Mapping
open MachCSL LeanRV64D M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode
open Reserve (Level)
open Captured (Live Supply FrameWrites)
set_option maxRecDepth 65536
set_option maxHeartbeats 2100000

def endpoint (c : Cursors) (n : Nat) (exit : PAddr) : PAddr :=
  if n * 4096 ≤ Captured.directBytes c then exit
  else match n with
    | 0 => exit
    | k + 1 => if (Grow.child c).isSome then endpoint (c.step 4096).2 k exit else Allocate.dest c

/-- Both reads of the ISA cell used to construct a leaf. Keep the
mask across repeated visits to the same encoder. -/
structure Policy (s : State) (word : PAddr) : Prop where
  armed : Report.Word s.mem (KA.highPA KA.isaExtensions+16) 4 2
  isa : Report.Word s.mem (KA.highPA KA.isaExtensions+8) 8 word

/-- Exact allocator cursors after consuming the requested table pages.
This function is only used on paths where every request succeeds. -/
def advance : Cursors → Nat → Cursors
  | c, 0 => c
  | c, n+1 => advance (c.step 4096).2 n

abbrev Goal := FreeRAM → Tree.Model → State → Prop

def Stopped (b : BootConfig) (pc : PAddr) (r : FreeRAM) (t : State) : Prop :=
  ∃ c l i s, Supply b c r ∧ Live b c s i ∧ Grow.child c = none ∧
    pc = Allocate.dest c ∧ Grow.Request s t c l

structure Reached (b : BootConfig) (exit pc : PAddr) (goal : Goal)
    (s : State) (r : FreeRAM) (tree : Tree.Model) (t : State) : Prop where
  writes : FrameWrites s.mem t.mem
  result : (pc = exit ∧ goal r tree t) ∨ Stopped b pc r t

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def resources (real : BootImage) (r : FreeRAM) (tree : Tree.Model) : IProp GF :=
  iprop(Tree.own tree ∗ real.pool r.free)

def result (cpu : CPU) (real : BootImage) (b : BootConfig) (exit pc : PAddr)
    (goal : Goal) (s : State) : IProp GF := iprop%
  ∃ t r tree, ⌜Reached b exit pc goal s r tree t⌝ ∗ t.own cpu ∗ resources real r tree

def path (cpu : CPU) (cfg : MConf) (K : IProp GF) (real : BootImage)
    (b : BootConfig) (pc : PAddr) (s : State) (tree : Tree.Model) (r : FreeRAM)
    (c : Cursors) (n : Nat) (exit : PAddr) (goal : Cursors → Goal) :=
  Binary.path phys K cpu cfg pc iprop(s.own cpu ∗ resources real r tree)
    rows (endpoint c n exit) (result cpu real b exit (endpoint c n exit) (goal (advance c n)) s)

end M0.Runtime.Metadata.Borrow.Mapping
