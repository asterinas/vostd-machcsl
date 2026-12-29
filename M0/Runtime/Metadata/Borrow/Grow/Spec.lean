import M0.Runtime.Metadata.Borrow.Grow.Code
import M0.Runtime.Metadata.Borrow.Tree.Open
import M0.Runtime.Metadata.Borrow.Captured.Advance
import M0.Runtime.Metadata.Borrow.Captured.Finish
import M0.Runtime.Metadata.Borrow.Captured.Extensions

/-! One absent non-leaf entry. Distinguish an exhausted pool, a page
outside the initial direct map and a page usable by the next level.
The last case gives the caller the new table and the updated parent. -/
namespace M0.Runtime.Metadata.Borrow.Grow
open MachCSL LeanRV64D M0.Early M0.Mapped Pools Allocation
open Iris Iris.BI Iris.ProofMode
open Reserve (Level)
open Captured (Live Supply FrameWrites)
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

/-- The instruction path takes a page from the cursor even if the
subsequent memset would be outside the current direct map. -/
def child (c : Cursors) : Option PAddr :=
  (c.step 4096).1.filter (fun a => decide (a.toNat + 4096 ≤ linearLimit))

def dest (c : Cursors) (l : Level) :=
  if (child c).isSome then Descend.exitPC l else Allocate.dest c

def slots (b : BootConfig) (i a : PAddr) (l : Level) :=
  Descend.address a (Index.target i (FrameMeta.trackedStart b)) l

structure Ready (b : BootConfig) (c : Cursors) (r : FreeRAM) (s : State)
    (i : PAddr) (bank : RamBank) (pa : PAddr) : Prop where
  live : Live b c s i
  supply : Supply b c r
  access : legal (s.regs.get 26) 8 bank = true
  addr : physical (s.regs.get 26) = pa

def Request (s t : State) (c : Cursors) (l : Level) : Prop :=
  ∃ x, Reserve.Post s x ∧ Allocate.Post x t c l

structure Advanced (b : BootConfig) (c : Cursors) (r : FreeRAM) (i a : PAddr)
    (l : Level) (u : State) : Prop where
  live : Live b (c.step 4096).2 u i
  supply : Supply b (c.step 4096).2 (r.takeRange a 4096)
  page : Page b a
  access : legal (u.regs.get (Descend.destReg l)) 8 b.ram = true
  addr : physical (u.regs.get (Descend.destReg l)) = slots b i a l

structure Post (b : BootConfig) (c : Cursors) (r : FreeRAM) (i : PAddr)
    (l : Level) (s u : State) : Prop where
  writes : FrameWrites s.mem u.mem
  stop : child c = none → Request s u c l
  «next» : ∀ {a}, child c = some a → Advanced b c r i a l u

variable [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]

def spare (r : FreeRAM) : Option PAddr → FreeRAM
  | none => r
  | some a => r.takeRange a 4096

def rest (real : BootImage) (pa : PAddr) (r : FreeRAM) (x : Option PAddr) : IProp GF :=
  iprop(Tree.material pa x ∗ real.pool (spare r x).free)

def contract (cpu : CPU) (b : BootConfig) (c : Cursors) (r : FreeRAM)
    (s : State) (i pa : PAddr) (l : Level) (real : BootImage) : Binary.Contract GF where
  entry := Reserve.request l
  pre := iprop(s.own cpu ∗ rest real pa r none)
  exitPC := dest c l
  code := rows l
  post := iprop% ∃ u : State, ⌜Post b c r i l s u⌝ ∗ u.own cpu ∗ rest real pa r (child c)

end M0.Runtime.Metadata.Borrow.Grow
