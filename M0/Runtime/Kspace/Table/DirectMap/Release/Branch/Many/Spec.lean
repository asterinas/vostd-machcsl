import M0.Runtime.Kspace.Table.DirectMap.Release.Branch.Base

/-! Reverse DFS over any mixture of leaf PTEs and pointers to
level-one tables. The scan reads only the parent page. A recursive
release at level one needs the child's metadata but no child PTEs. -/
namespace M0.Runtime.Kspace.Table.DirectMap.Release.Branch
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Cursor.Dfs.Start (Slice Depth)
open Cursor.Dfs
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

def program := Release.rows ++ extra

namespace Many
variable {allow : PAddr → Prop}
variable {b : BootConfig} {s t u v w z : State} {a child q : PAddr} {d i j n : Nat}
    {r : Slice} {f : Bytes} {m m' : Memory}

/-- The recursive case needs the level and an addressable lock byte.
The byte's value may already be zero if the same page occurs twice. -/
def Pointer (b : BootConfig) (m : Memory) (allow : PAddr → Prop) (f : Bytes) (i : Nat) : Prop :=
  ∃ q, allow q ∧ Table.Enter.selected f i = Encode.encoded q 0 ∧ Encode.Fits q ∧
    Slot.Frame b q ∧ Word m (Slot.pa b q 0 + 3) 1 1 ∧ Has m (Unlock.flag b q) 1

def Released (b : BootConfig) (m : Memory) (allow : PAddr → Prop) (f : Bytes) (i : Nat) : Prop :=
  Scan.Leaf (Table.Enter.selected f i) ∨
    ∃ q, allow q ∧ Table.Enter.selected f i = Encode.encoded q 0 ∧ Slot.Frame b q ∧
      Word m (Unlock.flag b q) 1 0

structure Ready (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (r : Slice)
    (allow : PAddr → Prop) (f : Bytes) : Prop extends Enter.Ready b s a d r where
  parent : allow a
  region : Memset.Region b.ram a 4096
  safe : Has s.mem (Unlock.flag b a) 1
  depth : 224 ≤ d
  slots : ∀ i, r.first ≤ i → i < r.stop →
    Scan.Leaf (Table.Enter.selected f i) ∨ Pointer b s.mem allow f i

structure Point (t : State) (a : PAddr) (r : Slice) (n : Nat) : Prop where
  args : Scan.Args t a n r.first
  current : t.regs.get 19 = Step.lower r (n-1)
  following : t.regs.get 26 = Step.lower r n

/-- The interval [n, stop) has already been released. The pointer is
never dereferenced again once n reaches the lower endpoint. -/
structure Loop (b : BootConfig) (s t : State) (a : PAddr) (d : Nat) (r : Slice)
    (allow : PAddr → Prop) (f : Bytes) (n : Nat) : Prop where
  stack : t.regs.get 2 = Enter.sp d
  gp : t.regs.get 3 = s.regs.get 3
  tp : t.regs.get 4 = s.regs.get 4
  saved : Callee.Frame.Saved Enter.bytes (Enter.sp d) s.regs t.mem
  node : t.regs.get 8 = Slot.va a 0
  high : t.regs.get 9 = r.high
  low : t.regs.get 18 = r.low
  stride : t.regs.get 20 = r.depth.word
  bias : t.regs.get 25 = Setup.metaBase
  mask : t.regs.get 27 = Cursor.Dfs.Start.ppnMask
  point : r.first < n → Point t a r n
  edits : Edits b d allow s.mem t.mem
  cleared : ∀ j, n ≤ j → j < r.stop → Released b t.mem allow f j

/-- Both a leaf test and a full recursive call restore these registers
before executing the common decrement. -/
structure Checked (b : BootConfig) (t u : State) (d : Nat) (allow : PAddr → Prop)
    (f : Bytes) (i : Nat) : Prop where
  keeps : ∀ k ∈ [2,3,4,8,9,18,19,20,21,22,23,24,25,26,27], u.regs.get k = t.regs.get k
  edits : u.mem = t.mem ∨ Edits b (d-112) allow t.mem u.mem
  released : Released b u.mem allow f i

structure Complete (b : BootConfig) (s t : State) (a : PAddr) (d : Nat) (r : Slice)
    (allow : PAddr → Prop) (f : Bytes) : Prop extends Returned b s t a d allow where
  cleared : ∀ i, r.first ≤ i → i < r.stop → Released b t.mem allow f i

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (s : State) (a : PAddr) (d : Nat) (r : Slice)
    (allow : PAddr → Prop) (f : Bytes) : Binary.Contract GF where
  entry := entryPC
  exitPC := jumpPc (s.regs.get 1)
  code := Branch.program
  pre := iprop(s.own cpu ∗ block a 4096 f)
  post := iprop% ∃ t : State, ⌜Complete b s t a d r allow f⌝ ∗ t.own cpu ∗ block a 4096 f

end Many
end M0.Runtime.Kspace.Table.DirectMap.Release.Branch
