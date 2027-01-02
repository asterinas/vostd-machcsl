import M0.Runtime.Kspace.Table.Boot.Install.Entries
import M0.Runtime.Kspace.Table.Boot.Linear.Geometry
import M0.Runtime.Kspace.Table.Boot.Linear.RootSlot
import M0.Runtime.Kspace.Table.Boot.Linear.RootRef
import M0.Runtime.Kspace.Table.Boot.Install.Link
import M0.Runtime.Kspace.Table.Boot.Install.Positioned
import M0.Runtime.Kspace.Table.Boot.Install.Finish
import M0.Runtime.Kspace.Table.DirectMap.Check.Link
import M0.Runtime.Kspace.Table.DirectMap.Loop.Link

/-! One child page for the first 512 GiB of the linear map. The
iterator and the descriptor agree on the number of completed slots.
Table bytes are owned separately from the metadata in State.mem. -/
namespace M0.Runtime.Kspace.Table.Boot.Linear
open MachCSL M0.Early M0.Mapped Allocation Metadata Metadata.Borrow FrameAllocator
open Iris Iris.BI Iris.ProofMode
open DirectMap

set_option maxRecDepth 65536
set_option maxHeartbeats 3600000

variable {b : BootConfig} {s t u v : State} {a word : PAddr} {i j : Nat}

theorem boundsRestored (kept : ∀ k ∈ DirectMap.Enter.slots.map Prod.fst, t.regs.get k = s.regs.get k) :
    savedBounds t = savedBounds s :=
  Prod.ext (kept 9 (by decide +kernel)) (Prod.ext (kept 18 (by decide +kernel)) (kept 8 (by decide +kernel)))

def table (word : PAddr) : Nat → Bytes :=
  Install.pages (fun _ => 0) 0 offset word

theorem slot (word : PAddr) (i j : Nat) :
    Table.Enter.selected (table word i) j =
      if j < i then PageEntry.value (offset j) (Leaf.byte word) else 0 :=
  Install.prefixSlot offset word i j

/-- The initial memory can be the current one. The implication records
preservation of both the read-only image and any disjoint cached pages. -/
structure Live (origin : Memory) (b : BootConfig) (m : Memory) (a word : PAddr) (i : Nat) : Prop where
  rootSlot : RootSlot m a
  region : Memset.Region b.ram (a+4096) 4096
  cursor : Cursor.New.Return.Positioned m (a+4096) b.limit cursorDepth
    (Stack.addr cursorDepth + 48) (direct (offset i))
  held : Cursor.Lock.Held b m (a+4096) b.limit
  parent : Report.Word m (Slot.pa b a 0) 2 256
  child : Report.Word m (Slot.pa b (a+4096) 0) 2 (BitVec.ofNat 16 i)
  isa : PTE.Encode.ISA m word b.harts
  siblings : PreservesSiblings b origin m a
  pages : ∀ {xs old}, (a+4096) ∉ xs → Pages b origin xs old → Pages b m xs old
  constants : ∀ {img : Image}, ReadOnly img origin → ReadOnly img m
  guardWord : Has m preemptPA 4
  slotRef : RootRef b m a

theorem Live.root {origin m : Memory} (h : Live origin b m a word i) : Slot.Frame b a :=
  h.slotRef.frame

structure Ready (origin : Memory) (b : BootConfig) (s : State) (a word : PAddr) (i : Nat) (gp : PAddr) : Prop where
  gp : s.regs.get 3 = gp
  live : Live origin b s.mem a word i
  loop : Loop.Ready s cursorDepth (offset i) (left b i)

def terminal (b : BootConfig) := Loop.targetPC (left b (count b))

structure Done (origin : Memory) (b : BootConfig) (t : State) (a word gp : PAddr) : Prop where
  live : Live origin b t.mem a word (count b)
  trace : ∃ s, Ready origin b s a word (count b) gp ∧ Loop.Post s t cursorDepth
    (offset (count b)) (left b (count b))

theorem Done.gp {origin : Memory} {gp : PAddr} (h : Done origin b t a word gp) :
    t.regs.get 3 = gp := by
  obtain ⟨_,ready,post⟩ := h.trace
  exact (Loop.post_gp post).trans ready.gp

def inspectRows := ((DirectMap.Loop.rows ++ DirectMap.Enter.rows) ++ Check.rows) ++ Branch.rows
def rows := inspectRows ++ (Install.rows ++ Install.finishRows)

def contract [Board] {hlc : HasLC} {GF : BundledGFunctors} [MachGS hlc GF] [CurCtx]
    (cpu : CPU) (origin : Memory) (b : BootConfig) (s : State) (a word : PAddr) (i : Nat) (gp : PAddr) : Binary.Contract GF where
  entry := DirectMap.returnPC
  exitPC := terminal b
  code := rows
  pre := iprop(s.own cpu ∗ block (a+4096) 4096 (table word i))
  post := iprop% ∃ t : State, ⌜Done origin b t a word gp ∧ savedBounds t = savedBounds s⌝ ∗
    t.own cpu ∗ block (a+4096) 4096 (table word (count b))

end M0.Runtime.Kspace.Table.Boot.Linear
