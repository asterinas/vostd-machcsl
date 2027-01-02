import M0.Runtime.Kspace.Table.Boot.Install.Series.Select
import M0.Runtime.Kspace.Table.Boot.Install.Leaf.Restore
import M0.Runtime.Kspace.Table.Boot.Linear.Fill.ChildSpec
import M0.Runtime.Kspace.Table.DirectMap.Forward.Advance.Link
import M0.Runtime.Kspace.Table.Largest.Next.Resume

/-! One request can span many consecutive vacant slots. Parameters
name the two independent intervals and the already selected table.
The initial handler has finished any required page-table allocations. -/
namespace M0.Runtime.Kspace.Table.Boot.Install.Series
open MachCSL LeanRV64D M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open DirectMap Linear Linear.Fill
open Install.Leaf (cursorBase)
open PadIntegral (Read)
open Report (Word)
open Iris Iris.BI Iris.ProofMode

set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

variable {b : BootConfig} {img : Image} {s t u v w z : State} {m o : Memory}
    {pa va n a word : PAddr} {l g : Page} {i k j : Nat}


structure Request where
  pa : PAddr
  va : PAddr
  amount : PAddr
  page : Page
  lock : Page
  node : PAddr
  word : PAddr
  exec : Bool

namespace Request

def mapper (q : Request) : Mapper := if q.exec then .kernel else .descriptors

theorem attributes (q : Request) : Mapper.attributes q.mapper = PageEntry.attributes q.exec := by
  unfold mapper
  cases q.exec <;> rfl

def first (q : Request) := start q.page q.va
def index (q : Request) (i : Nat) := i + q.first
def target (q : Request) (i : Nat) := pos q.page q.pa i
def address (q : Request) (i : Nat) := pos q.page q.va i
def bytes (q : Request) (i : Nat) := left q.page q.amount i
def stop (q : Request) := q.va + q.amount
def steps (q : Request) := length q.page q.va q.amount
def pc (q : Request) (i : Nat) := Loop.targetPCAt q.mapper (q.bytes i)
def table (q : Request) (i : Nat) := pages (fun _ => 0) q.first q.target q.word i q.exec
def levelAfter (q : Request) (i : Nat) := Forward.Advance.nextLevel q.page q.lock (q.address (i-1))

end Request

structure Valid (q : Request) : Prop where
  span : Span q.page q.pa q.va q.amount
  top : q.pa.toNat + q.amount.toNat ≤ 2^54
  bound : q.page.tag ≤ q.lock.tag
  edge : ∀ i, i < q.steps → Forward.Advance.crosses q.page q.lock (q.address i) →
    Forward.Boundary.Allowed q.page q.lock ∧ Forward.Boundary.InsideAt q.page q.lock (q.address i)

/-- State at Check.entry on iteration i. -/
structure Prepared (b : BootConfig) (q : Request) (s : State) (i : Nat) : Prop where
  ready : Leaf.Ready b s q.node q.page (q.address i) (q.target i) q.word (q.index i) (BitVec.ofNat 16 i) q.exec
  saved : ∃ t u, Largest.Next.PostAt q.mapper u t cursorDepth (q.target i) (q.address i) (q.bytes i) ∧
    DirectMap.Enter.Saved cursorDepth t.regs s.mem
  stop : Read imageBank s.mem (cursorBase + 96) 8 q.stop
  current : Read imageBank s.mem (cursorBase + 105) 1 q.lock.level
  gp : s.regs.get 3 = KA.cpuLocal

/-- Frame guarantee. The active count is the only descriptor field
that changes. The cursor's range and all higher guards are preserved. -/
structure Preserved (b : BootConfig) (q : Request) (o m : Memory) : Prop where
  edits : ChildEdits b q.node o m
  keep : ∀ {x k v}, Read imageBank o x k v →
    (physical (Stack.addr cursorDepth)).toNat ≤ (physical x).toNat →
    (physical x).toNat + k ≤ (physical (cursorBase + 104)).toNat →
    apart (physical (cursorBase + 80)) 8 (physical x) k →
    apart (physical (cursorBase + Check.slotOffset q.page)) 8 (physical x) k →
    Read imageBank m x k v

structure After (b : BootConfig) (q : Request) (t : State) (i : Nat) : Prop where
  iterated : ∃ z, Largest.Next.IteratedAt q.mapper z t cursorDepth (q.target i) (q.address i) (q.bytes i)
  fields : DirectMap.Enter.CursorFields t.mem cursorDepth (q.address i) q.stop (q.levelAfter i) q.lock
  active : Read imageBank t.mem (cursorBase + Check.slotOffset q.page) 8
    (if Forward.Advance.crosses q.page q.lock (q.address (i-1)) then 0 else 1)
  ptr : Read imageBank t.mem (cursorBase + Check.slotOffset q.page + 8) 8 (Slot.va q.node 0)
  count : Word t.mem (Slot.pa b q.node 0) 2 (BitVec.ofNat 16 i)
  gp : t.regs.get 3 = KA.cpuLocal

structure Result (b : BootConfig) (q : Request) (s t : State) (i : Nat) : Prop where
  after : After b q t i
  frame : Preserved b q s.mem t.mem
  savedRoot : ∀ {r : RegMap}, DirectMap.Enter.Saved cursorDepth r s.mem → t.regs.get 8 = r.get 8

def finishRowsAt (c : Mapper) := (Linear.exitRows ++ Forward.Boundary.rows) ++ Loop.rowsAt c
def oneRowsAt (c : Mapper) := Leaf.rows ++ finishRowsAt c
def rowsAt (c : Mapper) := DirectMap.Enter.rows ++ oneRowsAt c

abbrev finishRows := finishRowsAt .descriptors
abbrev oneRows := oneRowsAt .descriptors
abbrev rows := rowsAt .descriptors

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (b : BootConfig) (q : Request) (s : State) : Binary.Contract GF where
  entry := Check.entry
  exitPC := q.pc q.steps
  code := rowsAt q.mapper
  pre := iprop% s.own cpu ∗ block q.node 4096 (fun _ => 0)
  post := iprop% ∃ t : State, ⌜Result b q s t q.steps⌝ ∗
    t.own cpu ∗ block q.node 4096 (q.table q.steps)

end M0.Runtime.Kspace.Table.Boot.Install.Series
